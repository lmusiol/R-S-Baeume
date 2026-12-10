/-!
# Okasakis funktionale Rot-Schwarz-Bäume in Lean 4

Nur Kern-Lean (kein Mathlib nötig). Getestet mit Lean 4.36.0.

Aufbau
  1. Ordnung auf den Schlüsseln
  2. Datentypen und Operationen (Programm)
  3. Korrektheit der Operationen (Ordnung / Mengensemantik)
  4. Invarianten (Spezifikation)
  5. Erhalt der Rot-Schwarz-Invarianten
  6. Logarithmische Höhe
  7. Tests
  8. Ausgabe der Axiome
-/

namespace RBT

/-! ## 1. Ordnung auf den Schlüsseln

Wir verlangen eine strikte Totalordnung `<` mit entscheidbarem Vergleich. -/

class StrictOrder (α : Type) extends LT α where
  lt_irrefl    : ∀ a : α, ¬ a < a
  lt_trans     : ∀ {a b c : α}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : α, a < b ∨ a = b ∨ b < a
  decLt        : DecidableRel (α := α) (· < ·)

instance [StrictOrder α] : DecidableRel (α := α) (· < ·) := StrictOrder.decLt

instance : StrictOrder Nat where
  lt_irrefl := Nat.lt_irrefl
  lt_trans := Nat.lt_trans
  lt_trichotomy a b := by omega
  decLt := inferInstance

/-! ## 2. Datentypen und Operationen -/

inductive Color where
  | red | black
  deriving DecidableEq, Repr

open Color

inductive Tree (α : Type) where
  | leaf : Tree α
  | node (c : Color) (l : Tree α) (v : α) (r : Tree α) : Tree α
  deriving Repr

namespace Tree

variable {α : Type}

def size : Tree α → Nat
  | leaf => 0
  | node _ l _ r => size l + 1 + size r

def height : Tree α → Nat
  | leaf => 0
  | node _ l _ r => max (height l) (height r) + 1

/-- Inorder-Traversierung. -/
def toList : Tree α → List α
  | leaf => []
  | node _ l v r => toList l ++ v :: toList r

/-- Okasakis `balance`: beseitigt einen Rot-Rot-Konflikt unter einem schwarzen Knoten.
Alle vier Fälle haben dieselbe rechte Seite. -/
def balance : Color → Tree α → α → Tree α → Tree α
  | black, node red (node red a x b) y c, z, d
  | black, node red a x (node red b y c), z, d
  | black, a, x, node red (node red b y c) z d
  | black, a, x, node red b y (node red c z d) =>
      node red (node black a x b) y (node black c z d)
  | c, l, v, r => node c l v r

section Ops
variable [StrictOrder α]

/-- Rekursives Einfügen; Ergebnis hat ggf. eine rote Wurzel mit rotem Kind. -/
def ins (x : α) : Tree α → Tree α
  | leaf => node red leaf x leaf  --erstellt rote node mit übergebenem x & zwei leeren blättern aka. leaf
  | node c l y r =>               --sonst: Baum via c l y r übergebenen Baum zerlegen
      -- color
      --   left
      --     value y
      --       right
      if x < y then balance c (ins x l) y r -- x kleiner -> im linken teilbaum inserten & Farbe des aktiven Knoten ggfs. ausbalancieren
      else if y < x then balance c l y (ins x r) --
      else node c l y r -- baum unverändert zurückgeben

/-- Wurzel schwarz färben. -/
def blacken : Tree α → Tree α
  | leaf => leaf
  | node _ l v r => node black l v r

def insert (x : α) (t : Tree α) : Tree α := blacken (ins x t)

def member (x : α) : Tree α → Bool
  | leaf => false
  | node _ l y r => if x < y then member x l else if y < x then member x r else true

end Ops

def empty : Tree α := leaf

def ofList [StrictOrder α] (xs : List α) : Tree α :=
  xs.foldl (fun t x => insert x t) empty

/-! ## 3. Korrektheit: Ordnung und Mengensemantik

`balance` ordnet nur Teilbäume um, die Inorder-Liste bleibt gleich. -/

@[simp] theorem toList_balance (c : Color) (l : Tree α) (v : α) (r : Tree α) :
    (balance c l v r).toList = l.toList ++ v :: r.toList := by
  unfold balance
  split <;> simp_all [toList]

@[simp] theorem toList_blacken (t : Tree α) : (blacken t).toList = t.toList := by
  cases t <;> simp [blacken, toList]

/-- Ein Baum ist ein gültiger Suchbaum, wenn seine Inorder-Liste streng aufsteigend ist. -/
def Sorted [LT α] (t : Tree α) : Prop := t.toList.Pairwise (· < ·)

section Correct
variable [StrictOrder α]

/-- Lokale Charakterisierung der Sortiertheit (klassische BST-Eigenschaft). -/
theorem sorted_node {c : Color} {l : Tree α} {y : α} {r : Tree α} :
    Sorted (node c l y r) ↔
      Sorted l ∧ Sorted r ∧ (∀ a ∈ l.toList, a < y) ∧ (∀ b ∈ r.toList, y < b) := by
  simp only [Sorted, toList, List.pairwise_append, List.pairwise_cons, List.mem_cons]
  constructor
  · rintro ⟨hl, ⟨hyr, hr⟩, hly⟩
    exact ⟨hl, hr, fun a ha => hly a ha y (Or.inl rfl), hyr⟩
  · rintro ⟨hl, hr, hl', hr'⟩
    refine ⟨hl, ⟨hr', hr⟩, ?_⟩
    rintro a ha b (rfl | hb)
    · exact hl' a ha
    · exact StrictOrder.lt_trans (hl' a ha) (hr' b hb)

theorem sorted_balance (c : Color) (l : Tree α) (y : α) (r : Tree α) :
    Sorted (balance c l y r) ↔ Sorted (node c l y r) := by
  simp [Sorted, toList]

/-- `ins` fügt genau `x` hinzu (ohne die Ordnungs-Annahme beweisbar). -/
theorem mem_ins (x z : α) (t : Tree α) :
    z ∈ (ins x t).toList ↔ z = x ∨ z ∈ t.toList := by
  induction t with
  | leaf => simp [ins, toList]
  | node c l y r ihl ihr =>
    unfold ins
    split
    · simp only [toList_balance, toList, List.mem_append, List.mem_cons, ihl, or_assoc]
    · split
      · simp only [toList_balance, toList, List.mem_append, List.mem_cons, ihr,
          or_left_comm]
      · rename_i h1 h2
        have : x = y := by
          rcases StrictOrder.lt_trichotomy x y with h | h | h
          · exact absurd h h1
          · exact h
          · exact absurd h h2
        subst this
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · simp [toList]
          · exact h

/-- `ins` erhält die Sortierung. -/
theorem sorted_ins (x : α) (t : Tree α) (h : Sorted t) : Sorted (ins x t) := by
  induction t with
  | leaf => simp [ins, Sorted, toList]
  | node c l y r ihl ihr =>
    obtain ⟨hl, hr, hly, hyr⟩ := sorted_node.mp h
    unfold ins
    split
    · rename_i hxy
      rw [sorted_balance, sorted_node]
      refine ⟨ihl hl, hr, ?_, hyr⟩
      intro a ha
      rcases (mem_ins x a l).mp ha with rfl | ha
      · exact hxy
      · exact hly a ha
    · split
      · rename_i hxy hyx
        rw [sorted_balance, sorted_node]
        refine ⟨hl, ihr hr, hly, ?_⟩
        intro b hb
        rcases (mem_ins x b r).mp hb with rfl | hb
        · exact hyx
        · exact hyr b hb
      · exact h

theorem sorted_insert (x : α) (t : Tree α) (h : Sorted t) : Sorted (insert x t) := by
  simpa [Sorted, insert] using sorted_ins x t h

/-- Mengensemantik von `insert`. -/
theorem mem_insert (x z : α) (t : Tree α) :
    z ∈ (insert x t).toList ↔ z = x ∨ z ∈ t.toList := by
  simp [insert, mem_ins]

/-- `member` ist korrekt, wenn der Baum sortiert ist. -/
theorem member_iff (x : α) (t : Tree α) (h : Sorted t) :
    member x t = true ↔ x ∈ t.toList := by
  induction t with
  | leaf => simp [member, toList]
  | node c l y r ihl ihr =>
    obtain ⟨hl, hr, hly, hyr⟩ := sorted_node.mp h
    unfold member
    split
    · rename_i hxy
      rw [ihl hl]
      simp only [toList, List.mem_append, List.mem_cons]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | rfl | h)
        · exact h
        · exact absurd hxy (StrictOrder.lt_irrefl _)
        · exact absurd (StrictOrder.lt_trans hxy (hyr _ h)) (StrictOrder.lt_irrefl _)
    · split
      · rename_i hxy hyx
        rw [ihr hr]
        simp only [toList, List.mem_append, List.mem_cons]
        constructor
        · intro h; exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact absurd (StrictOrder.lt_trans (hly _ h) hyx) (StrictOrder.lt_irrefl _)
          · exact absurd hyx (StrictOrder.lt_irrefl _)
          · exact h
      · rename_i hxy hyx
        have : x = y := by
          rcases StrictOrder.lt_trichotomy x y with h | h | h
          · exact absurd h hxy
          · exact h
          · exact absurd h hyx
        subst this
        simp [toList]

end Correct

/-! ## 4. Rot-Schwarz-Invarianten

Ein Baum ist ein Rot-Schwarz-Baum (`IsRB`), wenn
  (1) die Wurzel schwarz ist,
  (2) kein roter Knoten ein rotes Kind hat (`NoRR`),
  (3) alle Pfade zu Blättern gleich viele schwarze Knoten haben (`HBal`).

Beim Einfügen wird (2) vorübergehend verletzt: `ins` liefert ggf. einen roten Knoten
mit rotem Kind. Das beschreibt `Near`: "beide Kinder sind in Ordnung, die Wurzel selbst nicht
unbedingt". -/

def isBlack : Tree α → Bool
  | node red .. => false
  | _ => true

/-- Kein roter Knoten hat ein rotes Kind. -/
def NoRR : Tree α → Prop
  | leaf => True
  | node red l _ r => isBlack l = true ∧ isBlack r = true ∧ NoRR l ∧ NoRR r
  | node black l _ r => NoRR l ∧ NoRR r

/-- Beinahe-gültig: nur an der Wurzel darf Rot-Rot auftreten. -/
def Near : Tree α → Prop
  | leaf => True
  | node _ l _ r => NoRR l ∧ NoRR r

/-- Schwarzhöhe (entlang des linken Pfads gezählt, Blätter zählen 0). -/
def bh : Tree α → Nat
  | leaf => 0
  | node red l _ _ => bh l
  | node black l _ _ => bh l + 1

/-- Alle Pfade haben dieselbe Schwarzhöhe. -/
def HBal : Tree α → Prop
  | leaf => True
  | node _ l _ r => HBal l ∧ HBal r ∧ bh l = bh r

structure IsRB (t : Tree α) : Prop where
  root_black : isBlack t = true
  noRR : NoRR t
  hbal : HBal t

theorem NoRR.near {t : Tree α} (h : NoRR t) : Near t := by
  cases t with
  | leaf => trivial
  | node c l v r => cases c <;> simp_all [NoRR, Near]

/-! ### Verhalten von `balance` -/

theorem bh_balance (c : Color) (l : Tree α) (v : α) (r : Tree α) :
    bh (balance c l v r) = bh (node c l v r) := by
  unfold balance
  split <;> simp_all [bh]

theorem hbal_balance (c : Color) (l : Tree α) (v : α) (r : Tree α)
    (hl : HBal l) (hr : HBal r) (h : bh l = bh r) : HBal (balance c l v r) := by
  unfold balance
  split <;> simp_all [HBal, bh] <;> omega

/-- Ist `t` beinahe gültig und hat nicht die Rot-Rot-Form, so ist `t` gültig. -/
theorem noRR_of_near {t : Tree α} (ht : Near t)
    (h1 : ∀ a x b y c, ¬ t = node red (node red a x b) y c)
    (h2 : ∀ a x b y c, ¬ t = node red a x (node red b y c)) : NoRR t := by
  cases t with
  | leaf => trivial
  | node c ll x lr =>
    cases c with
    | black => exact ht
    | red =>
      obtain ⟨hl, hr⟩ := ht
      rcases ll with _ | ⟨_ | _, a, x', b⟩ <;> rcases lr with _ | ⟨_ | _, c, y, d⟩
      all_goals first
        | exact absurd rfl (h1 _ _ _ _ _)
        | exact absurd rfl (h2 _ _ _ _ _)
        | simp_all [NoRR, isBlack]

theorem noRR_balance_black (l : Tree α) (v : α) (r : Tree α)
    (h : (NoRR l ∧ Near r) ∨ (Near l ∧ NoRR r)) : NoRR (balance black l v r) := by
  unfold balance
  split <;> try (simp_all [NoRR, Near, isBlack]; done)
  rename_i h1 h2 h3 h4
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨hl, noRR_of_near hr (fun a x b y c => h3 a x b y c rfl)
      (fun a x b y c => h4 a x b y c rfl)⟩
  · exact ⟨noRR_of_near hl (fun a x b y c => h1 a x b y c rfl)
      (fun a x b y c => h2 a x b y c rfl), hr⟩

theorem balance_red (l : Tree α) (v : α) (r : Tree α) :
    balance red l v r = node red l v r := by
  simp [balance]
/-! ### `insert` erhält die Invarianten

Hauptlemma über `ins`: Für einen gültigen Baum `t` (`HBal`, `NoRR`) gilt
  * das Ergebnis ist beinahe gültig (`Near`), und voll gültig (`NoRR`), falls `t` schwarze Wurzel hat,
  * die Schwarzhöhe bleibt erhalten und alle Pfade bleiben gleich lang (`HBal`). -/

theorem blacken_isRB (t : Tree α) (hn : Near t) (hh : HBal t) : IsRB (blacken t) := by
  cases t with
  | leaf => exact ⟨rfl, trivial, trivial⟩
  | node c l v r =>
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨h3, h4, h5⟩ := hh
    exact ⟨rfl, ⟨h1, h2⟩, h3, h4, h5⟩

theorem isRB_empty : IsRB (empty : Tree α) := ⟨rfl, trivial, trivial⟩

section Invariants
variable [StrictOrder α]

theorem ins_inv (x : α) (t : Tree α) (hh : HBal t) (hn : NoRR t) :
    (isBlack t = true → NoRR (ins x t)) ∧ Near (ins x t) ∧
    HBal (ins x t) ∧ bh (ins x t) = bh t := by
  induction t with
  | leaf => simp [ins, NoRR, Near, HBal, bh, isBlack]
  | node c l y r ihl ihr =>
    obtain ⟨hbl, hbr, hbe⟩ := hh
    cases c with
    | red =>
      obtain ⟨hlb, hrb, hnl, hnr⟩ := hn
      obtain ⟨ihl1, ihl2, ihl3, ihl4⟩ := ihl hbl hnl
      obtain ⟨ihr1, ihr2, ihr3, ihr4⟩ := ihr hbr hnr
      have l1 := ihl1 hlb
      have r1 := ihr1 hrb
      unfold ins
      split
      · rw [balance_red]; simp_all [NoRR, Near, HBal, bh, isBlack]
      · split
        · rw [balance_red]; simp_all [NoRR, Near, HBal, bh, isBlack]
        · simp_all [NoRR, Near, HBal, bh, isBlack]
    | black =>
      obtain ⟨hnl, hnr⟩ := hn
      obtain ⟨ihl1, ihl2, ihl3, ihl4⟩ := ihl hbl hnl
      obtain ⟨ihr1, ihr2, ihr3, ihr4⟩ := ihr hbr hnr
      unfold ins
      split
      · have h1 := noRR_balance_black (ins x l) y r (Or.inr ⟨ihl2, hnr⟩)
        have h2 := hbal_balance black (ins x l) y r ihl3 hbr (by rw [ihl4]; exact hbe)
        have h3 := bh_balance black (ins x l) y r
        refine ⟨fun _ => h1, h1.near, h2, ?_⟩
        rw [h3]; simp [bh, ihl4]
      · split
        · have h1 := noRR_balance_black l y (ins x r) (Or.inl ⟨hnl, ihr2⟩)
          have h2 := hbal_balance black l y (ins x r) hbl ihr3 (by rw [ihr4]; exact hbe)
          have h3 := bh_balance black l y (ins x r)
          refine ⟨fun _ => h1, h1.near, h2, ?_⟩
          rw [h3]; simp [bh]
        · simp_all [NoRR, Near, HBal, bh, isBlack]

/-- Hauptsatz: `insert` erhält die Rot-Schwarz-Invarianten. -/
theorem isRB_insert (x : α) (t : Tree α) (h : IsRB t) : IsRB (insert x t) := by
  have ⟨_, hnear, hhbal, _⟩ := ins_inv x t h.hbal h.noRR
  exact blacken_isRB _ hnear hhbal

theorem isRB_ofList (xs : List α) : IsRB (ofList xs) := by
  unfold ofList
  suffices ∀ t : Tree α, IsRB t → IsRB (xs.foldl (fun t x => insert x t) t) from
    this empty isRB_empty
  induction xs with
  | nil => intro t h; exact h
  | cons x xs ih => intro t h; exact ih _ (isRB_insert x t h)

theorem sorted_ofList (xs : List α) : Sorted (ofList xs) := by
  unfold ofList
  suffices ∀ t : Tree α, Sorted t → Sorted (xs.foldl (fun t x => insert x t) t) from
    this empty (by simp [Sorted, empty, toList])
  induction xs with
  | nil => intro t h; exact h
  | cons x xs ih => intro t h; exact ih _ (sorted_insert x t h)

end Invariants

/-! ## 5. Logarithmische Höhe

Beweisidee:
  * Ein HBal-Baum mit Schwarzhöhe `b` hat mindestens `2^b - 1` Knoten.
  * Wegen `NoRR` ist die Höhe höchstens `2·b` (bei schwarzer Wurzel), denn auf jedem Pfad
    steht zwischen zwei roten Knoten mindestens ein schwarzer.
  * Also `2^(height/2) ≤ 2^b ≤ n + 1`, d.h. `height ≤ 2·log₂(n+1)`. -/

theorem size_ge (t : Tree α) (h : HBal t) : 2 ^ bh t ≤ size t + 1 := by
  induction t with
  | leaf => simp [bh, size]
  | node c l v r ihl ihr =>
    obtain ⟨hl, hr, heq⟩ := h
    have h1 := ihl hl
    have h2 := ihr hr
    rw [← heq] at h2
    cases c with
    | red => simp only [bh, size]; omega
    | black => simp only [bh, size, Nat.pow_succ]; omega

theorem height_le (t : Tree α) (hh : HBal t) (hn : NoRR t) :
    height t ≤ 2 * bh t + 1 ∧ (isBlack t = true → height t ≤ 2 * bh t) := by
  induction t with
  | leaf => simp [height, bh, isBlack]
  | node c l v r ihl ihr =>
    obtain ⟨hbl, hbr, heq⟩ := hh
    cases c with
    | red =>
      obtain ⟨hlb, hrb, hnl, hnr⟩ := hn
      have h1 := (ihl hbl hnl).2 hlb
      have h2 := (ihr hbr hnr).2 hrb
      simp only [height, bh, isBlack]
      refine ⟨by omega, by simp⟩
    | black =>
      obtain ⟨hnl, hnr⟩ := hn
      have h1 := (ihl hbl hnl).1
      have h2 := (ihr hbr hnr).1
      simp only [height, bh, isBlack]
      refine ⟨by omega, fun _ => by omega⟩

/-- **Hauptsatz (Höhenschranke)**: Ein Rot-Schwarz-Baum mit `n` Knoten hat Höhe ≤ 2·log₂(n+1). -/
theorem height_le_log (t : Tree α) (h : IsRB t) :
    height t ≤ 2 * Nat.log2 (size t + 1) := by
    --  für jeden Baum t gilt: die höhe von t ist höchstens doppelt so groß wie der log2 (Knotenzahl von t + 1). Bewiesen anhand h1,h2,h3
  have h1 := (height_le t h.hbal h.noRR).2 h.root_black
  -- weil t ausgeglichen ist, keine RR-Verstöße & ne schwarze Wurzel hat, folgt: height t ≤ 2 * bh t
  -- .2 holt den 2. Teil des erhaltenen Beweispakets, h.root_black liefert die erwähnte schwarze wurzel
  have h2 := size_ge t h.hbal
  -- Aus der ausgeglichenen Schwarzhöhe folgt eine untere Schranke für die Knotenzahl.
  have h3 : bh t ≤ Nat.log2 (size t + 1) := (Nat.le_log2 (by omega)).mpr h2
  -- Potenzschranke wird in Logarithmusschranke übersetzt, .mpr h2 => Aus der rechten seite der Äquivalenz - Potenzschranke h2 - wird die linke seite abgeleitet. Omega beweist, das size t + 1 positiv ist.
  omega -- Omega verbindet h1 und h3 zur höhenschranke, bh t = Schwarzhöhe des Baums t

section Final
variable [StrictOrder α]

/-- Jeder durch `insert` aufgebaute Baum hat logarithmische Höhe. -/
theorem height_insert (x : α) (t : Tree α) (h : IsRB t) :
    height (insert x t) ≤ 2 * Nat.log2 (size (insert x t) + 1) :=
  height_le_log _ (isRB_insert x t h)

theorem height_ofList (xs : List α) :
    height (ofList xs) ≤ 2 * Nat.log2 (size (ofList xs) + 1) :=
  height_le_log _ (isRB_ofList xs)

/-- Streng sortiert impliziert duplikatfrei: `insert` erzeugt eine echte Menge. -/
theorem nodup_of_sorted (t : Tree α) (h : Sorted t) : t.toList.Nodup :=
  List.Pairwise.imp (fun hab => fun heq => by subst heq; exact StrictOrder.lt_irrefl _ hab) h

end Final

end Tree
end RBT

/-! ## 6. Ausprobieren -/
/-
open RBT in
#eval (Tree.ofList [5, 3, 8, 1, 4, 7, 9, 2, 6]).toList
open RBT in
#eval (Tree.ofList [1, 2, 3, 4, 5, 6, 7]) -- sortierte Eingabe bleibt balanciert
open RBT in
#eval (Tree.ofList (List.range 100000)).height   -- ≤ 2·log₂(100001) ≈ 33
open RBT in
#eval Tree.member 42 (Tree.ofList (List.range 100))
-/
/-! ## 6. (KI-generierte) Tests

Drei Werkzeuge:
  * `render`: zeichnet einen Baum als Text (um 90° gedreht, Wurzel links,
    rechtes Kind oben, linkes unten; `B` = schwarz, `R` = rot).
  * Bool-Prüfer: `isRBb`, `heightOk`, `ascending` prüfen die Invarianten zur Laufzeit.
  * `runTests`: gibt pro Test eine Zeile ✓/✗ aus und wirft bei Fehlschlag einen Fehler. -/

namespace RBT.Tree

variable {α : Type}

/-! ### Darstellung -/

/-- Wert mit Farbe, z. B. `4B` oder `3R`. -/
def showNode [ToString α] (c : Color) (v : α) : String :=
  toString v ++ (match c with | Color.red => "R" | Color.black => "B")

def renderAux [ToString α] : String → Tree α → List String
  | _, leaf => []
  | ind, node c l v r =>
      renderAux (ind ++ "    ") r ++ [ind ++ showNode c v] ++ renderAux (ind ++ "    ") l

/-- Baum als mehrzeiliger Text. -/
def render [ToString α] (t : Tree α) : String :=
  match renderAux "" t with
  | [] => "(leer)"
  | ls => "\n".intercalate ls

/-! ### Laufzeit-Prüfer (Bool-Versionen der Invarianten) -/

/-- `some b`, falls alle Pfade Schwarzhöhe `b` haben und kein Rot-Rot vorkommt, sonst `none`. -/
def checkRB : Tree α → Option Nat
  | leaf => some 0
  | node c l _ r =>
      match checkRB l, checkRB r with
      | some hl, some hr =>
          if hl = hr then
            match c with
            | Color.black => some (hl + 1)
            | Color.red   => if isBlack l && isBlack r then some hl else none
          else none
      | _, _ => none

/-- Wurzel schwarz, kein Rot-Rot, gleiche Schwarzhöhe. -/
def isRBb (t : Tree α) : Bool := isBlack t && (checkRB t).isSome

/-- Höhenschranke aus Abschnitt 5: `height ≤ 2·log₂(n+1)`. -/
def heightOk (t : Tree α) : Bool :=
  decide (t.height ≤ 2 * Nat.log2 (t.size + 1))

section Tests
variable [StrictOrder α]

/-- Liste streng aufsteigend? -/
def ascending : List α → Bool
  | a :: b :: rest => decide (a < b) && ascending (b :: rest)
  | _ => true

end Tests

/-! ### Hilfsfunktionen für Testdaten -/

instance : StrictOrder Int where
  lt_irrefl a := by omega
  lt_trans h1 h2 := by omega
  lt_trichotomy a b := by omega
  decLt := inferInstance

def ofNats (xs : List Nat) : Tree Nat := Tree.ofList xs

/-- Alle Permutationen (fügt `x` an jeder Stelle jeder Permutation des Rests ein). -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
      (perms xs).flatMap fun p =>
        (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

/-- Deterministische Pseudozufallszahlen (LCG), Werte in 0..999. -/
def pseudoRandom : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s =>
      let s' := (s * 1103515245 + 12345) % 2147483648
      (s' / 65536 % 1000) :: pseudoRandom n s'

/-- Duplikate entfernen (Reihenfolge egal, nur für den Vergleich). -/
def dedup (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ### Testfälle -/

/-- Alle Einfügereihenfolgen von 0..n-1: gültiger RB-Baum, Inorder sortiert, Höhe ok. -/
def testPermutations (n : Nat) : Bool :=
  (perms (List.range n)).all fun p =>
    let t := ofNats p
    isRBb t && t.toList == List.range n && heightOk t

/-- Aufsteigende und absteigende Eingabe der Größe `n`. -/
def testLarge (n : Nat) : Bool :=
  let up   := ofNats (List.range n)
  let down := ofNats ((List.range n).reverse)
  isRBb up && isRBb down && heightOk up && heightOk down &&
  up.toList == List.range n && down.toList == List.range n

/-- Pseudozufällige Eingabe (mit Duplikaten): Inhalt, Größe, Mitgliedschaft. -/
def testRandom (seed : Nat) : Bool :=
  let xs := pseudoRandom 300 seed
  let t  := ofNats xs
  isRBb t && heightOk t && ascending t.toList &&
  t.size == (dedup xs).length &&
  xs.all (fun x => Tree.member x t) &&
  (List.range 20).all (fun i => !Tree.member (1000 + i) t)

/-- Invarianten nach *jedem* einzelnen Einfügen, nicht nur am Ende. -/
def invariantsEveryStep (xs : List Nat) : Bool :=
  (xs.foldl (fun (acc : Tree Nat × Bool) x =>
      let t' := Tree.insert x acc.1
      (t', acc.2 && isRBb t')) (Tree.empty, true)).2

def runTests (tests : List (String × Bool)) : IO Unit := do
  let mut bad := 0
  for (name, ok) in tests do
    let mark := if ok then "✓" else "✗"
    IO.println s!"  {mark} {name}"
    if !ok then bad := bad + 1
  if bad > 0 then
    throw (IO.userError s!"{bad} Test(s) fehlgeschlagen")
  IO.println s!"Alle {tests.length} Tests bestanden."

/-! ### Ausgabe: so sehen die Bäume aus -/
#eval IO.println ""
#eval IO.println "HINWEIS: Die Rot-Schwarz-Bäume sind um 90° gekippt!"
#eval IO.println ""
#eval IO.println "-------------------------------"
#eval IO.println ""
#eval IO.println "1,2,3 -> alle schwarz"
#eval IO.println ""
#eval IO.println (render (ofNats [1, 2, 3]))
#eval IO.println ""
#eval IO.println "-------------------------------"
#eval IO.println ""
#eval IO.println "2,1,3 -> zwei rote Kinder"
#eval IO.println ""
#eval IO.println (render (ofNats [2, 1, 3]))          -- zwei rote Kinder
#eval IO.println ""
#eval IO.println "-------------------------------"
#eval IO.println ""
#eval IO.println "1,2,3,4 -> 4 hängt rot unten"
#eval IO.println ""
#eval IO.println (render (ofNats [1, 2, 3, 4]))       -- 4 hängt rot unter
#eval IO.println ""
#eval IO.println "-------------------------------"
#eval IO.println ""
#eval IO.println "Baum mit Zahlen 0-12"
#eval IO.println ""
#eval IO.println (render (ofNats (List.range 12)))
#eval IO.println ""
#eval IO.println "-------------------------------"
#eval IO.println ""


/-! ### 7. Tests -/

#eval runTests [
  -- feste Beispiele (erwartete Form als Text)
  ("leerer Baum",
    render (Tree.empty : Tree Nat) == "(leer)"),
  ("Einzelknoten ist schwarz",
    render (ofNats [42]) == "42B"),
  ("[1,2,3] wird rotiert, Wurzel 2",
    render (ofNats [1, 2, 3]) == "    3B\n2B\n    1B"),
  ("[3,2,1] ergibt dieselbe Form",
    render (ofNats [3, 2, 1]) == "    3B\n2B\n    1B"),
  ("[2,1,3] bleibt mit roten Kindern",
    render (ofNats [2, 1, 3]) == "    3R\n2B\n    1R"),
  ("[1,2,3,4] hängt 4 rot an",
    render (ofNats [1, 2, 3, 4]) == "        4R\n    3B\n2B\n    1B"),

  -- Inhalt
  ("Inorder von [5,3,8,1,4,7,9,2,6] ist 1..9",
    (ofNats [5, 3, 8, 1, 4, 7, 9, 2, 6]).toList == List.range' 1 9),
  ("Duplikate werden ignoriert",
    (ofNats [3, 3, 3, 1, 1, 2, 2]).toList == [1, 2, 3]),
  ("100× derselbe Wert ergibt Größe 1",
    (ofNats (List.replicate 100 7)).size == 1),
  ("negative Zahlen (Int)",
    (Tree.ofList ([-3, 5, -1, 0, 2, -8] : List Int)).toList == [-8, -3, -1, 0, 2, 5]),

  -- member
  ("member: gerade Zahlen drin, ungerade nicht",
    let t := ofNats ((List.range 50).map (· * 2))
    (List.range 50).all (fun i => Tree.member (2 * i) t && !Tree.member (2 * i + 1) t)),
  ("member im leeren Baum",
    !Tree.member 1 (Tree.empty : Tree Nat)),

  -- Persistenz: altes Objekt bleibt unverändert
  ("insert verändert den alten Baum nicht",
    let t := ofNats [1, 2, 3]
    let t' := Tree.insert 4 t
    t.size == 3 && t'.size == 4 && !Tree.member 4 t && Tree.member 4 t'),

  -- Invarianten
  ("alle Permutationen von 0..n-1, n ≤ 7 (5914 Eingaben)",
    (List.range 8).all testPermutations),
  ("sortiert/absteigend, Größen bis 5000",
    [0, 1, 2, 3, 10, 100, 1000, 5000].all testLarge),
  ("20 pseudozufällige Eingaben à 300 Werte",
    (List.range 20).all fun s => testRandom (s + 1)),
  ("Invarianten nach jedem Einfügeschritt (2000 Werte)",
    invariantsEveryStep (pseudoRandom 2000 99)),

  -- Sanity-Check der Prüfer: kaputte Bäume müssen erkannt werden
  ("Prüfer erkennt Rot-Rot",
    !isRBb (node Color.black leaf 1
        (node Color.red leaf 2 (node Color.red leaf 3 leaf)) : Tree Nat)),
  ("Prüfer erkennt ungleiche Schwarzhöhe",
    !isRBb (node Color.black (node Color.black leaf 1 leaf) 2 leaf : Tree Nat)),
  ("Prüfer erkennt rote Wurzel",
    !isRBb (node Color.red leaf 1 leaf : Tree Nat)),
  ("Prüfer erkennt unsortierten Baum",
    !ascending (node Color.black leaf 2 (node Color.red leaf 1 leaf) : Tree Nat).toList)
]

#eval IO.println ""

-- Höhe gegen bewiesene Schranke für wachsende, sortierte Eingaben.
#eval show IO Unit from do
  for n in [1, 10, 100, 1000, 10000, 100000] do
    let t := ofNats (List.range n)
    IO.println s!"n = {n}: Höhe {t.height}, Schranke {2 * Nat.log2 (n + 1)}"

end RBT.Tree

#eval IO.println ""



/-! ## 8. Welche Axiome stecken in den Beweisen? -/
#print axioms RBT.Tree.isRB_insert
#print axioms RBT.Tree.height_le_log
#print axioms RBT.Tree.member_iff
#print axioms RBT.Tree.sorted_insert
