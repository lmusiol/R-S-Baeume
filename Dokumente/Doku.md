# Rot-Schwarz-Bäume in Lean 4: Implementierung und Korrektheitsbeweis


Dokumentation zur Seminararbeit. Alle Code-Snippets stammen aus `RB-Tree.lean`, die Zeilenangaben beziehen sich auf dieselbe.

> **Aufgabe:** "Als Projekt sollen Red-Black-Trees in Lean realisiert werden (Okasaki’s functional red-black trees) und bewiesen werden, dass die Implementierung korrekt ist und dass der Baum immer logarithmische Höhe hat."

**Ergebnis:** Alles ist in `RB-Tree.lean` umgesetzt und bewiesen. Die Datei kompiliert mit Lean 4.36.0 ohne Fehler und Warnungen, enthält keine Platzhalter  "`sorry`" und braucht kein Mathlib. Die Hauptsätze hängen nur von den Standardaxiomen `propext*` aka. "propositional extensionality" und `Quot.sound**` ab (`#print axioms`, Zeilen 735–738). Zusätzlich prüfen 21 Laufzeittests die Implementierung (Abschnitt 7); sie ergänzen die Beweise, ersetzen sie aber nicht.

*Propext legt fest, dass zwei logisch äquivalente Propositionen tatsächlich gleich sind.

**Quot.sound sorgt dafür, dass verwandte Elemente im Quotienten-Typ tatsächlich als gleich gelten. Andernfalls wäre Quot bloß ein Wrapper der ursprünglichen Elemente.

=> Quotienten-Typ = Typkonstruktor, der Elemente anhand einer Äquivalenzrelation zu gemeinsamen Äquivalenzklassen zusammenfasst. Beispiel: Unterteilt alle nat. Zahlen anhand der Relation "hinterlässt bei Division mit 2 den gleichen Rest" in 2 Äquivalenzklassen, gerade und ungerade.

```bash
lake env lean .\HOS\RB-Tree.lean     # keine Fehlermeldung = alle Beweise vom Kernel akzeptiert
```

## Inhalt

1. Überblick
2. Ausgangspunkt und Beweisidee
3. Mathematische Grundlagen
4. Das Programm
5. Die Spezifikation
6. Die Beweise
7. Tests
8. Hinweise und Grenzen
9. Lean-Taktiken im Kurzglossar
10. Quellen

---

## 1. Überblick

### Aufgabe und Umsetzung

| Teil der Aufgabe | Aussage | Satz (Zeilen) |
|---|---|---|
| Implementierung | Okasakis `balance`, `ins`, `insert`, `member` | 67–106 |
| Korrektheit (Inhalt) | `insert` fügt genau x hinzu | `mem_insert` (198–201) |
| Korrektheit (Ordnung) | `insert` erhält die Suchbaum-Eigenschaft | `sorted_insert` (194–196) |
| Korrektheit (Suche) | Für sortierte Bäume gilt `member x t = true ↔ x ∈ t.toList` | `member_iff` (203–238) |
| Korrektheit (Struktur) | `insert` erhält die Rot-Schwarz-Invarianten | `isRB_insert` (390–392) |
| Logarithmische Höhe | Höhe ≤ 2·⌊log₂(n+1)⌋ | `height_le_log` (452–463) |
| Anwendung auf „immer“ | Gilt für jeden per `insert` gebauten Baum | `isRB_ofList`, `height_ofList` (394–400, 473–476) |

### Aufbau der Datei

Maßgeblich sind die Überschriften im Code.

| Abschnitt | Zeilen | Inhalt |
|---|---|---|
| 1. Ordnung auf den Schlüsseln | 17–34 | Typklasse `StrictOrder` |
| 2. Datentypen und Operationen | 35–106 | `Tree`, `balance`, `ins`, `insert`, `member`, `ofList` |
| 3. Korrektheit: Ordnung und Mengensemantik | 108–239 | `toList_balance`, `mem_ins`, `sorted_insert`, `member_iff` |
| 4. Rot-Schwarz-Invarianten | 241–410 | Definitionen, Lemmata zu `balance`, `ins_inv`, `isRB_insert` |
| 5. Logarithmische Höhe | 412–481 | `size_ge`, `height_le`, `height_le_log` |
| 6. Ausprobieren | 486–496 | alte `#eval`-Beispiele (auskommentiert) |
| 7. Tests | 497–730 | Baumdarstellung, Prüfer, 21 Tests, Höhentabelle |
| 8. Axiome | 734–738 | `#print axioms` |

---

## 2. Ausgangspunkt und Beweisidee

### 2.1 Warum die Höhe zählt

Suchen und Einfügen im Suchbaum gehen einmal von der Wurzel nach unten. Ihre Kosten sind also proportional zur **Höhe** des Baums. Ein Baum mit n Knoten kann aber sehr unterschiedlich hoch sein.

### 2.2 Untere Schranke (klassisch)

In einem Binärbaum hat jeder Knoten höchstens 2 Kinder, deshalb liegen auf Ebene i höchstens 2ⁱ Knoten. Bei Höhe h (gezählt in Knoten auf dem längsten Pfad, also Ebenen 0 bis h−1) gilt:

> n ≤ 2⁰ + 2¹ + … + 2ʰ⁻¹ = 2ʰ − 1, also **h ≥ log₂(n+1)**

Kein Binärbaum ist also flacher als logarithmisch. Diese Schranke gilt für jeden Binärbaum und wird in der Lean-Datei nicht formalisiert, da die Aufgabe nur die **obere** Schranke verlangt.

### 2.3 Obere Schranke: das eigentliche Problem

Ein Suchbaum, in den man sortierte Werte einzeln einfügt, entartet zur Liste mit Höhe n. Die obere Schranke gilt nur für Bäume, die jemand ausbalanciert. Vollständig gefüllte Bäume erfüllen sie genau, lassen sich aber nach einem einzelnen Einfügen nicht billig erhalten.

### 2.4 Die Idee der Rot-Schwarz-Bäume

Jeder Knoten bekommt eine Farbe. Drei lokale Regeln (Abschnitt 5) erzwingen eine **ungefähre** Balance. Das Ergebnis lautet

> log₂(n+1) ≤ Höhe ≤ 2·log₂(n+1)

Der längste Pfad ist höchstens doppelt so lang wie der kürzeste.

### 2.5 Beweisplan

Die Beweisführung hat drei Teile, die in Abschnitt 6 ausgeführt werden:

1. **Höhenschranke:** Aus den Invarianten folgt Höhe ≤ 2·⌊log₂(n+1)⌋ (6.1).
2. **Struktur:** `insert` erhält die Invarianten, sodass jeder per `insert` gebaute Baum die Schranke erfüllt (6.2).
3. **Ordnung:** `insert` erhält die Suchbaum-Eigenschaft und fügt genau das richtige Element hinzu (6.3).

Teil 1 sagt, was die Invarianten bringen. Teil 2 sagt, dass sie nie verloren gehen. Teil 3 ist von den Farben unabhängig und sichert, dass der Baum als Suchbaum funktioniert.

---

## 3. Mathematische Grundlagen

### 3.1 Strikte Totalordnung auf den Schlüsseln

Die Schlüssel brauchen eine Relation `<` mit vier Eigenschaften (Zeilen 21–26):

```lean
class StrictOrder (α : Type) extends LT α where
  lt_irrefl    : ∀ a : α, ¬ a < a
  lt_trans     : ∀ {a b c : α}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : α, a < b ∨ a = b ∨ b < a
  decLt        : DecidableRel (α := α) (· < ·)
```

| Eigenschaft | Bedeutung | Wo gebraucht |
|---|---|---|
| irreflexiv | kein Schlüssel ist kleiner als er selbst | `member_iff`: schließt Widersprüche in den Fällen x<y und y<x aus |
| transitiv | a<b und b<c ⇒ a<c | `sorted_node` (lokale ⇔ globale Sortiertheit), `member_iff` |
| trichotom | je zwei Schlüssel sind kleiner, gleich oder größer | `mem_ins`, `member_iff`: „weder x<y noch y<x“ ⇒ x = y |
| entscheidbar | `if x < y` ist im Programm auswertbar | `ins`, `member` |

Der Code vergleicht nur mit `<`. Dass „weder x<y noch y<x“ wirklich „gleich“ bedeutet, garantiert erst die Trichotomie. Ein Gegenbeispiel wäre die Teilmengen-Relation: {1} und {2} sind weder in der einen noch in der anderen Richtung Teilmenge und auch nicht gleich. Solche Schlüssel taugen für den Baum nicht.

Für `Nat` gibt es eine Instanz (Zeilen 29–34). Für die Tests kommt eine Instanz für `Int` hinzu (Zeilen 560–564).

### 3.2 Bäume als induktive Menge und strukturelle Induktion

Ein Baum ist entweder ein Blatt oder ein Knoten aus Farbe, linkem Teilbaum, Wert und rechtem Teilbaum, wobei die Teilbäume wieder Bäume sind. Fast alle Beweise haben deshalb dieselbe Form (das „Dominoprinzip“):

- **Anfang:** Die Aussage gilt für das Blatt.
- **Schritt:** Gilt sie für den linken und den rechten Teilbaum (die **Induktionsannahme**), dann auch für den Knoten darüber.

In Lean sieht das so aus:

```lean
induction t with
| leaf => ...                          -- Anfang
| node c l y r ihl ihr => ...          -- Schritt, ihl und ihr sind die Induktionsannahmen
```

`ihl` und `ihr` sind die Aussage, angewandt auf `l` bzw. `r`. Weil ein Knoten zwei Teilbäume hat, gibt es zwei Induktionsannahmen.

### 3.3 Logarithmus und Zweierpotenzen

`Nat.log2 m` ist der abgerundete Logarithmus ⌊log₂ m⌋. Die wichtigste Eigenschaft ist (für m ≠ 0):

> 2ᵇ ≤ m ⇔ b ≤ ⌊log₂ m⌋

Damit kommt man von „der Baum hat mindestens 2ᵇ Knoten“ zu „b ist höchstens logarithmisch groß“ (Lean: `Nat.le_log2`, benutzt in Zeile 461).

### 3.4 Zählargument

Die Beweise zur Höhe sind eine Variante des Arguments aus 2.2: Man zählt, wie viele Knoten ein Baum mindestens hat, wenn er eine bestimmte Höhe erreicht. Dort zählen die Ebenen, hier zählen die **schwarzen Knoten** auf einem Pfad.

---

## 4. Das Programm

### 4.1 Datentypen (Zeilen 37–48)

```lean
inductive Color where
  | red | black
  deriving DecidableEq, Repr

inductive Tree (α : Type) where
  | leaf : Tree α
  | node (c : Color) (l : Tree α) (v : α) (r : Tree α) : Tree α
  deriving Repr
```

Das Blatt zählt als schwarz. Hilfsfunktionen sind `size` (Anzahl Knoten, Zeilen 52–54), `height` (Zeilen 56–58) und `toList` (Inorder-Liste, Zeilen 61–63).

`height` zählt **Knoten** auf dem längsten Pfad: `height leaf = 0`, ein einzelner Knoten hat Höhe 1.

### 4.2 `balance`: die Rotation (Zeilen 67–73)

```lean
def balance : Color → Tree α → α → Tree α → Tree α
  | black, node red (node red a x b) y c, z, d
  | black, node red a x (node red b y c), z, d
  | black, a, x, node red (node red b y c) z d
  | black, a, x, node red b y (node red c z d) =>
      node red (node black a x b) y (node black c z d)
  | c, l, v, r => node c l v r
```

Beim Einfügen kann ein roter Knoten unter einem roten entstehen. `balance` behebt das unter einem schwarzen Knoten. Je nachdem, wo der rote Enkel hängt, gibt es vier Fälle, die alle zum selben Baum umgebaut werden:

```
Fall 1                 Fall 2                 Fall 3                 Fall 4

      z(S)                   z(S)                   x(S)                   x(S)
     /    \                 /    \                 /    \                 /    \
   y(R)    d              x(R)    d              a      z(R)            a      y(R)
  /    \                 /    \                      /    \                   /    \
x(R)    c               a      y(R)               y(R)    d                 b      z(R)
/  \                           /  \               /  \                             /  \
a   b                         b    c             b    c                           c    d

                 alle vier Fälle ergeben denselben Baum:

                                  y(R)
                                 /    \
                              x(S)    z(S)
                              /  \    /  \
                             a    b  c    d
```

In allen vier Fällen bleibt die Reihenfolge a, x, b, y, c, z, d (Inorder) gleich. Greift kein Muster, bleibt der Knoten unverändert (letzte Zeile).

### 4.3 Einfügen und Suchen (Zeilen 79–99)

```lean
def ins (x : α) : Tree α → Tree α
  | leaf => node red leaf x leaf
  | node c l y r =>
      if x < y then balance c (ins x l) y r
      else if y < x then balance c l y (ins x r)
      else node c l y r

def blacken : Tree α → Tree α
  | leaf => leaf
  | node _ l v r => node black l v r

def insert (x : α) (t : Tree α) : Tree α := blacken (ins x t)

def member (x : α) : Tree α → Bool
  | leaf => false
  | node _ l y r => if x < y then member x l else if y < x then member x r else true
```

(Im Code stehen in `ins` zusätzliche erklärende Kommentare, die hier weggelassen sind.)

- `ins` fügt x als **roten** Blattknoten ein und ruft auf dem Rückweg `balance` auf. Ist x schon vorhanden, bleibt der Baum unverändert.
- `insert` färbt danach die Wurzel schwarz.
- `member` ist die gewöhnliche binäre Suche.

### 4.4 Baum aus einer Liste (Zeilen 103–106)

```lean
def empty : Tree α := leaf

def ofList [StrictOrder α] (xs : List α) : Tree α :=
  xs.foldl (fun t x => insert x t) empty
```

`ofList` fügt die Elemente nacheinander in den leeren Baum ein.

---

## 5. Die Spezifikation

### 5.1 Suchbaum-Eigenschaft (Zeile 121)

```lean
def Sorted [LT α] (t : Tree α) : Prop := t.toList.Pairwise (· < ·)
```

Ein Baum ist sortiert, wenn seine Inorder-Liste streng aufsteigend ist. Die klassische lokale Form („links alles kleiner, rechts alles größer“) beweist `sorted_node` (Zeilen 127–138).

### 5.2 Rot-Schwarz-Invarianten (Zeilen 252–281)

```lean
def isBlack : Tree α → Bool
  | node red .. => false
  | _ => true

def NoRR : Tree α → Prop
  | leaf => True
  | node red l _ r => isBlack l = true ∧ isBlack r = true ∧ NoRR l ∧ NoRR r
  | node black l _ r => NoRR l ∧ NoRR r

def Near : Tree α → Prop
  | leaf => True
  | node _ l _ r => NoRR l ∧ NoRR r

def bh : Tree α → Nat
  | leaf => 0
  | node red l _ _ => bh l
  | node black l _ _ => bh l + 1

def HBal : Tree α → Prop
  | leaf => True
  | node _ l _ r => HBal l ∧ HBal r ∧ bh l = bh r

structure IsRB (t : Tree α) : Prop where
  root_black : isBlack t = true
  noRR : NoRR t
  hbal : HBal t
```

Ein Baum ist ein Rot-Schwarz-Baum (`IsRB`), wenn drei Invarianten gelten:

| Invariante | Bedeutung | Zweck |
|---|---|---|
| `root_black` | Die Wurzel ist schwarz | Normierung, macht die Höhenschranke 2b statt 2b+1 |
| `NoRR` | Kein roter Knoten hat ein rotes Kind | begrenzt die Höhe durch die Schwarzhöhe: Höhe ≤ 2b |
| `HBal` | Alle Pfade zu Blättern haben gleich viele schwarze Knoten | die schwarzen Knoten bilden ein vollständiges „Skelett“: n+1 ≥ 2ᵇ |

Die **Schwarzhöhe** `bh t` ist die Anzahl schwarzer Knoten auf einem Pfad zum Blatt. Das Blatt zählt 0. `HBal` verlangt in jedem Knoten gleiche Werte links und rechts, deshalb genügt es, den linken Pfad zu zählen.

**Beispiele.** Der Baum `ofList [1, 2, 3, 4, 5, 6, 7]` ist komplett schwarz: Die Ausgabe des `#eval` im auskommentierten Block (Zeile 491) zeigt nur `black`-Knoten. Der Baum erfüllt alle drei Regeln, hat `bh = 3` und `size = 7`, also 2³ = 8 = size + 1. Die Schranke aus `size_ge` ist hier genau erreicht. Zwei Bäume, die jeweils eine Regel verletzen:

```
 verletzt NoRR              verletzt HBal
     3(S)                       2(S)
     /                         /    \
   2(R)                      1(S)    Blatt
   /                         Pfad links: 2 schwarze Knoten
 1(R)  ← rot unter rot       Pfad rechts: 1 schwarzer Knoten
```

### 5.3 Der Zwischenzustand `Near`

Während `ins` läuft, darf `NoRR` kurz verletzt sein, aber nur an der Wurzel des gerade bearbeiteten Teilbaums. Das beschreibt `Near`: Beide Kinder sind in Ordnung, die Wurzel selbst nicht unbedingt. `balance` oder spätestens `blacken` stellt danach alles wieder her:

```
gültiger Baum ──ins──▶ Near-Baum ──balance (unterwegs) / blacken (am Ende)──▶ gültiger Baum (IsRB)
```

### 5.4 Zwei unabhängige Eigenschaften

| | Rot-Schwarz-Invarianten (`IsRB`) | Suchbaum-Eigenschaft (`Sorted`) |
|---|---|---|
| Beschreibt | Form und Balance (Farben) | Ordnung der Schlüssel |
| Sichert | logarithmische Höhe (Effizienz) | Suche findet richtig, Inhalt stimmt (Korrektheit) |
| Wird bewiesen durch | `isRB_insert` | `sorted_insert` |

Ein Baum kann sortiert, aber unbalanciert sein (eine entartete Liste), oder balanciert, aber unsortiert. Erst beide zusammen ergeben einen funktionierenden Suchbaum mit garantierter Effizienz.

---

## 6. Die Beweise

### 6.1 Teil 1: Aus den Invarianten folgt die Höhenschranke

Sei n = `size t` und b = `bh t`. Das Ergebnis folgt aus drei Schritten.

#### Lemma A (Mindestgröße), Zeilen 420–430

```lean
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
```

**Aussage:** Ein Baum mit `HBal` und Schwarzhöhe b hat mindestens 2ᵇ − 1 Knoten.

**Schlüsselbeobachtung:** size(t) + 1 = (size(l) + 1) + (size(r) + 1), denn das „+1“ des Wurzelknotens wird genau durch das „+1“ der Aufzählung verbraucht.

Sei c die gemeinsame Schwarzhöhe von l und r (`heq : bh l = bh r`). Die Induktionsannahmen lauten 2ᶜ ≤ size(l)+1 und 2ᶜ ≤ size(r)+1.

| Fall | Rechnung |
|---|---|
| Blatt | 2⁰ = 1 ≤ 0 + 1 |
| Schwarzer Knoten | b = c+1, und n+1 = (size l + 1) + (size r + 1) ≥ 2ᶜ + 2ᶜ = 2ᶜ⁺¹ = 2ᵇ |
| Roter Knoten | b = c, und n+1 ≥ 2ᶜ + 2ᶜ ≥ 2ᵇ |

Der Rest ist lineare Arithmetik, die `omega` erledigt (2ᶜ wird dabei als Unbekannte behandelt).

#### Lemma B (Höchsthöhe), Zeilen 432–450

```lean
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
```

**Aussage:** Ist `HBal` und `NoRR` erfüllt, gilt height ≤ 2b+1, und bei schwarzer Wurzel sogar height ≤ 2b.

**Warum zwei Aussagen auf einmal?** Ein roter Knoten hat nur schwarze Kinder (`NoRR`). Für ihn braucht man deshalb von den Kindern die starke Aussage „schwarze Wurzel ⇒ ≤ 2b“. Ein schwarzer Knoten hat beliebige Kinder und kommt mit der schwächeren Aussage aus. Beweist man nur eine der beiden, trägt die Induktion nicht.

| Fall | Rechnung |
|---|---|
| Blatt | 0 ≤ 0 |
| Roter Knoten | b = bh l = bh r. Die Kinder sind schwarz, haben also nach Induktionsannahme Höhe ≤ 2b. Damit gilt height(t) ≤ 2b+1. Die zweite Aussage ist leer, weil die Wurzel nicht schwarz ist. |
| Schwarzer Knoten | Die Kinder haben Schwarzhöhe b−1 und nach Induktionsannahme Höhe ≤ 2(b−1)+1. Damit gilt height(t) ≤ [2(b−1)+1] + 1 = 2b. Das erste „+1“ stammt aus der Induktionsannahme, das zweite vom Wurzelknoten. |

**Anschauung:** Auf jedem Pfad steht zwischen zwei roten Knoten mindestens ein schwarzer. Der Pfad kann also im Höchstfall zwischen jedem Paar schwarzer Knoten einen roten haben („S, R, S, R, …“).

#### Satz C (Hauptsatz), Zeilen 452–463

```lean
theorem height_le_log (t : Tree α) (h : IsRB t) :
    height t ≤ 2 * Nat.log2 (size t + 1) := by
  have h1 := (height_le t h.hbal h.noRR).2 h.root_black
  have h2 := size_ge t h.hbal
  have h3 : bh t ≤ Nat.log2 (size t + 1) := (Nat.le_log2 (by omega)).mpr h2
  omega
```

1. Die Wurzel ist schwarz, also gilt nach Lemma B: height ≤ 2b (`h1`).
2. Lemma A liefert 2ᵇ ≤ n+1 (`h2`). Nach 3.3 folgt b ≤ ⌊log₂(n+1)⌋ (`h3`).
3. Einsetzen ergibt height ≤ 2b ≤ 2·⌊log₂(n+1)⌋. ∎

**Beispiele.**

| n | untere Schranke ⌈log₂(n+1)⌉ | obere Schranke 2·⌊log₂(n+1)⌋ |
|---|---|---|
| 7 | 3 | 6 |
| 100.000 | 17 | 32 |
| 1.000.000 | 20 | 38 |

Für `List.range 100000` liefert die Höhentabelle (Zeilen 722–726, siehe 7.4) die Höhe 22, also mitten im erlaubten Bereich 17 bis 32. Der Kommentar im auskommentierten `#eval` (Zeile 493) nennt „≈ 33“. Mit der abgerundeten `Nat.log2` lautet die bewiesene Schranke 32.

**Zusammenhang der Invarianten:** Der kürzeste Pfad hat mindestens b Knoten (alle schwarzen), der längste höchstens 2b (schwarz und rot im Wechsel). Kein Pfad ist also mehr als doppelt so lang wie ein anderer.

### 6.2 Teil 2: `insert` erhält die Invarianten

Satz C hilft nur, wenn jeder per `insert` gebaute Baum `IsRB` erfüllt. Das ist die eigentliche Beweisarbeit.

#### Idee

`ins` fügt den neuen Wert als **roten** Knoten ein. Das ändert keine Schwarzhöhe, denn Rot zählt nicht. Verletzt werden kann nur `NoRR` (rot unter rot). `balance` repariert das auf dem Rückweg.

#### Hilfslemmata zu `balance`

| Lemma (Zeilen) | Aussage | Warum es stimmt |
|---|---|---|
| `toList_balance` (112–115) | Die Inorder-Liste bleibt gleich | `balance` hängt nur Teilbäume um |
| `bh_balance` (290–293) | Die Schwarzhöhe `bh` bleibt gleich | `bh` zählt nur den linken Pfad. Vorher führt dieser von der schwarzen Wurzel über höchstens rote Knoten zu `a`, also `bh a + 1`. Nachher ist die Wurzel rot, und ihr linkes Kind `node black a x b` zählt ebenfalls `bh a + 1`. Gleichheit der vier Teilbäume wird hier noch nicht gebraucht. |
| `hbal_balance` (295–299) | `HBal` bleibt erhalten | In allen vier Fällen haben a, b, c, d dieselbe Schwarzhöhe k (folgt aus `HBal` der Eingabe). Der neue Knoten ist rot mit zwei schwarzen Kindern, die beide Schwarzhöhe k+1 haben. |
| `balance_red` (328–329) | Unter einem roten Knoten tut `balance` nichts | Die vier Muster verlangen alle eine schwarze Wurzel |
| `noRR_of_near` (301–315) | Ein `Near`-Baum, der nicht die Rot-Rot-Form hat, ist `NoRR` | Bei schwarzer Wurzel fallen `Near` und `NoRR` zusammen. Bei roter Wurzel verbieten die beiden Rot-Rot-Formen genau die roten Kinder. |
| `noRR_balance_black` (317–326) | Ist ein Kind `NoRR` und das andere `Near`, so ist `balance black l v r` ein `NoRR`-Baum | Greift ein Muster, hat der neue rote Knoten zwei schwarze Kinder. Greift keines, folgt `NoRR` aus `noRR_of_near`. |

```lean
theorem noRR_balance_black (l : Tree α) (v : α) (r : Tree α)
    (h : (NoRR l ∧ Near r) ∨ (Near l ∧ NoRR r)) : NoRR (balance black l v r)
```

#### Hauptlemma `ins_inv` (Zeilen 350–388)

```lean
theorem ins_inv (x : α) (t : Tree α) (hh : HBal t) (hn : NoRR t) :
    (isBlack t = true → NoRR (ins x t)) ∧ Near (ins x t) ∧
    HBal (ins x t) ∧ bh (ins x t) = bh t
```

Für einen gültigen Baum `t` (`HBal`, `NoRR`) gilt:

- `ins x t` ist `Near`,
- ist die Wurzel von `t` schwarz, ist `ins x t` sogar `NoRR`,
- `HBal` bleibt erhalten, und `bh (ins x t) = bh t`.

Der Beweis läuft per Induktion über `t`:

| Fall | Argument |
|---|---|
| Blatt | `ins` liefert einen roten Knoten mit zwei Blättern: `Near`, `HBal`, Schwarzhöhe 0 wie vorher |
| Roter Knoten | Seine Kinder sind schwarz (`hlb`, `hrb`), also liefert `ins` dort nach Induktionsannahme `NoRR`-Bäume (`l1`, `r1`). Der Knoten ist höchstens an der Wurzel Rot-Rot, also `Near`. `balance` tut hier nichts (`balance_red`). |
| Schwarzer Knoten | Ein Kind wird verändert und ist danach `Near` (`ihl2` bzw. `ihr2`), das andere bleibt `NoRR` (`hnr` bzw. `hnl`). Genau das ist die Voraussetzung von `noRR_balance_black`. Der Knoten ist danach `NoRR`, und `HBal` sowie `bh` folgen aus `hbal_balance` und `bh_balance`. |
| Element vorhanden | Der Baum bleibt unverändert |

Das Ergebnis: Ein Rot-Rot-Konflikt wandert höchstens **eine Ebene** nach oben. Sobald er auf einen schwarzen Vater trifft, wird er beseitigt.

#### Zusammensetzen (Zeilen 337–345, 390–400)

```lean
theorem blacken_isRB (t : Tree α) (hn : Near t) (hh : HBal t) : IsRB (blacken t) := by
  ...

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
```

- `blacken_isRB`: Ein `Near`-Baum mit `HBal` wird nach dem Schwärzen der Wurzel zu einem `IsRB`-Baum. Die Wurzel ist schwarz. Die Kinder sind `NoRR`, das ist die Definition von `Near`. `HBal` hängt nicht von der Farbe ab.
- `isRB_insert`: `ins_inv` liefert `Near` und `HBal`, `blacken_isRB` den Rest.
- `isRB_ofList`: Induktion über die Eingabeliste. Der leere Baum ist gültig (`isRB_empty`, Zeile 345), und jedes `insert` führt von einem gültigen Baum zu einem gültigen Baum. Dasselbe Argument gilt für jede beliebige Folge von `insert`-Aufrufen.

Zusammen mit Satz C folgt `height_ofList` (Zeilen 473–476): Jeder per `ofList` oder `insert` gebaute Baum hat Höhe ≤ 2·⌊log₂(n+1)⌋. Das ist die Bedeutung von „immer logarithmische Höhe“ in der Aufgabenstellung.

### 6.3 Teil 3: Ordnung und Inhalt

Dieser Teil ist von den Farben unabhängig.

**`mem_ins`** (Zeilen 145–168): `z ∈ (ins x t).toList ↔ z = x ∨ z ∈ t.toList`. Das Einfügen fügt also genau x hinzu und verliert nichts. Der Beweis läuft per Induktion über `t`:

| Fall | Argument |
|---|---|
| Blatt | `ins` liefert einen einzelnen Knoten mit x |
| x < y | x wird links eingefügt, danach folgt `balance`. Nach `toList_balance` ändert sich der Inhalt nicht, und die Induktionsannahme für `l` genügt. |
| y < x | wie oben, auf der rechten Seite |
| weder noch | Die Trichotomie liefert x = y. Dann ist x schon im Baum, und `ins` gibt ihn unverändert zurück. |

**`sorted_ins`** (Zeilen 170–192): Ist `t` sortiert, dann auch `ins x t`. Mit `sorted_node` und `mem_ins` folgt: Für x < y sind alle Elemente von `ins x l` kleiner als y, denn sie sind entweder x (und x < y) oder alte Elemente von `l`. Für y < x gilt dasselbe rechts.

**`sorted_insert`** (194–196) und **`mem_insert`** (198–201) übertragen beides auf `insert`, denn `blacken` ändert die Inorder-Liste nicht (`toList_blacken`).

**`member_iff`** (Zeilen 203–238): Für sortierte Bäume gilt `member x t = true ↔ x ∈ t.toList`. Im Fall x < y sucht `member` links. Die Richtung „∈ ⇒ gefunden“ braucht, dass x weder gleich y sein kann (dann wäre x < x, Widerspruch zur Irreflexivität) noch rechts von y liegen kann (aus x < y und y < x folgt per Transitivität x < x). Im Fall y < x gilt es spiegelbildlich.

Zusammen sagen diese Sätze: Das Ergebnis von `insert` ist sortiert und enthält genau die alten Elemente plus x. Da eine streng aufsteigende Liste durch ihre Elementmenge eindeutig bestimmt ist, bleibt kein Spielraum für eine falsche Implementierung. Weitere Folgerungen: `sorted_ofList` (Zeilen 402–408) und `nodup_of_sorted` (Zeilen 478–479, ein sortierter Baum enthält keine Duplikate).

### 6.4 Wie die Sätze zusammenhängen

```
Teil 3 (Ordnung)                          Teil 2 (Struktur)                    Teil 1 (Höhe)

StrictOrder                               bh_balance                           size_ge  (2^b ≤ n+1)
   │                                      hbal_balance                         height_le (h ≤ 2b)
   ├─ sorted_node                         noRR_of_near                               │
   │     │                                      │                                    │
toList_balance ─ mem_ins                  noRR_balance_black                          │
   │       │                                    │                                    │
   └─ sorted_ins ─ sorted_insert          ins_inv ─ isRB_insert ─ isRB_ofList        │
   └─ member_iff                                       │                              │
                                                       └──────── height_le_log ──────┘
                                                                       │
                                                         height_insert, height_ofList
```

---

## 7. Tests

Die Beweise gelten für alle Bäume. Die Tests (Zeilen 497–730) prüfen zusätzlich konkrete Läufe und machen die Bäume sichtbar. Dieser Teil ist KI-generiert (so im Code vermerkt) und gehört nicht zum formalen Beweis.

### 7.1 Werkzeuge

| Werkzeug | Zeilen | Aufgabe |
|---|---|---|
| `render` (mit `showNode`, `renderAux`) | 511–524 | zeichnet einen Baum als Text, um 90° gekippt: Wurzel links, rechtes Kind oben, linkes unten, `B` = schwarz, `R` = rot |
| `checkRB`, `isRBb` | 528–542 | Bool-Version von `IsRB`: Wurzel schwarz, kein Rot-Rot, gleiche Schwarzhöhe |
| `heightOk` | 544–546 | Bool-Version der Höhenschranke height ≤ 2·⌊log₂(n+1)⌋ |
| `ascending` | 551–554 | Liste streng aufsteigend? |
| `perms`, `pseudoRandom`, `dedup` | 568–584 | Testdaten: alle Permutationen, deterministische Pseudozufallszahlen (LCG), Duplikate entfernen |
| `testPermutations`, `testLarge`, `testRandom`, `invariantsEveryStep` | 588–614 | zusammengesetzte Prüfungen |
| `runTests` | 616–624 | gibt pro Test `✓` oder `✗` aus und wirft bei Fehlschlag einen Fehler |

Die Prüfer sind nicht mit den Beweisen verbunden (`isRBb` ist keine bewiesene Entsprechung von `IsRB`). Deshalb prüfen vier Tests, dass sie kaputte Bäume ablehnen.

### 7.2 Die Baumdarstellung lesen

Der Baum ist nach links gekippt. Die Einrückung zeigt die Tiefe. Für `[1,2,3,4]` (Ausgabeblock, Zeilen 626–655) erscheint:

```
        4R        ← rechtes Kind von 3, rot
    3B            ← rechtes Kind der Wurzel
2B                ← Wurzel
    1B            ← linkes Kind der Wurzel
```

Bei `[2,1,3]` bleiben beide Kinder rot, weil `blacken` nur die Wurzel färbt:

```
    3R
2B
    1R
```

### 7.3 Die 21 Tests (Zeilen 658–718)

| Gruppe | Anzahl | Inhalt |
|---|---|---|
| feste Beispiele | 6 | leerer Baum, Einzelknoten, `[1,2,3]`, `[3,2,1]`, `[2,1,3]`, `[1,2,3,4]` als erwarteter Text |
| Inhalt | 4 | Inorder von `[5,3,8,1,4,7,9,2,6]`, Duplikate, 100× derselbe Wert, negative Zahlen (`Int`) |
| `member` | 2 | gerade Zahlen drin und ungerade nicht, leerer Baum |
| Persistenz | 1 | `insert` verändert den alten Baum nicht |
| Invarianten | 4 | alle Permutationen von 0..n−1 für n ≤ 7 (1+1+2+6+24+120+720+5040 = 5914 Eingaben), sortierte und absteigende Eingaben bis 5000, 20 Zufallseingaben à 300 Werte, Invarianten nach jedem Einfügeschritt (2000 Werte) |
| Selbsttest der Prüfer | 4 | Rot-Rot, ungleiche Schwarzhöhe, rote Wurzel und unsortierter Baum werden erkannt |

Am Ende erscheint `Alle 21 Tests bestanden.`

### 7.4 Höhentabelle (Zeilen 722–726)

Für sortierte Eingaben `List.range n` vergleicht die Tabelle die tatsächliche Höhe mit der bewiesenen Schranke 2·⌊log₂(n+1)⌋:

| n | Höhe | Schranke |
|---|---|---|
| 1 | 1 | 2 |
| 10 | 5 | 6 |
| 100 | 9 | 12 |
| 1000 | 15 | 18 |
| 10000 | 18 | 26 |
| 100000 | 22 | 32 |

### 7.5 Was Tests nicht leisten

Sie prüfen endlich viele Eingaben. Dass die Höhenschranke und die Invarianten für **alle** Bäume gelten, folgt allein aus den Beweisen in Abschnitt 6.

---

## 8. Hinweise und Grenzen

- **Höhenzählung:** `height` zählt Knoten (ein einzelner Knoten hat Höhe 1). Zählt man in Kanten, ist die Höhe um 1 kleiner. Die untere Schranke lautet in Knoten log₂(n+1), in Kanten log₂(n+1) − 1.
- **„Immer“ gilt für Bäume, die über `empty` und `insert` entstehen** (`isRB_insert`, `isRB_ofList`). Der Typ `Tree` erzwingt die Invarianten nicht, man könnte mit `node` von Hand einen unbalancierten Baum bauen (extrinsischer Ansatz). Die Höhenschranke gilt für jeden Baum mit `IsRB`.
- **Untere Schranke nicht formalisiert:** In Lean ist nur die obere Schranke bewiesen. Die untere (2.2) ist das klassische Zählargument und gilt für jeden Binärbaum.
- **Laufzeit:** Bewiesen ist die Höhe. Dass `insert` und `member` O(log n) Schritte brauchen, folgt daraus informell, nicht als formales Laufzeitmodell.
- **Tests sind kein Beweis:** Die Laufzeittests (Abschnitt 7) decken endlich viele Fälle ab und sind KI-generiert. Die Prüfer `isRBb` und `heightOk` sind nicht formal mit `IsRB` und `height_le_log` verbunden.
- **Nicht enthalten:** `delete`. Okasaki behandelt Löschen nicht, und die Aufgabe verlangt es nicht.
- **Mögliche Erweiterungen:** intrinsische Typisierung (Schwarzhöhe im Typ), Vergleichszähler für ein Laufzeitmodell, Mathlib-`LinearOrder` statt `StrictOrder`.

---

## 9. Lean-Taktiken im Kurzglossar

Wer die Beweise im Code mitlesen möchte, findet hier die wichtigsten Befehle.

| Befehl | Bedeutung |
|---|---|
| `induction t with` | Induktion über den Baum, ein Zweig pro Konstruktor (`leaf`, `node`) |
| `cases c with` | Fallunterscheidung (z. B. rot/schwarz), ohne Induktionsannahme |
| `unfold f` | ersetzt `f` durch seine Definition |
| `split` | Fallunterscheidung über ein `if` oder `match` in der Definition |
| `simp`, `simp_all` | vereinfacht das Ziel bzw. alle Annahmen mit Rechenregeln |
| `omega` | löst lineare Ungleichungen über `Nat` automatisch |
| `rw [h]` | ersetzt im Ziel die linke durch die rechte Seite von `h` |
| `obtain ⟨a, b⟩ := h` | zerlegt eine Annahme `A ∧ B` in ihre Teile |
| `exact t` | schließt das Ziel mit dem Beweis `t` |
| `have h := …` | fügt einen Zwischenschritt hinzu |
| `refine ⟨_, _⟩` | zerlegt ein `∧`-Ziel in zwei Teilziele |

---

## 10. Quellen

- Chris Okasaki: *Red-Black Trees in a Functional Setting*, Journal of Functional Programming 9(4), 1999.
- Andrew W. Appel: *Efficient Verified Red-Black Trees*, 2011 (Vorbild für die Aufteilung in `NoRR`, `HBal` und „beinahe gültige“ Bäume).
- *Theorem Proving in Lean 4* und *Functional Programming in Lean*, <https://lean-lang.org>.