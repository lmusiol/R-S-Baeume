import Mathlib.Tactic


--------------------------------------------------------------

/-
  DEMO #1
Was passiert hier?
Step-by-Step live erklären:
Lean-Befehl                     Bedeutung
theorem                         Definiert einen mathematischen Satz
(a b : Nat)                     Deklariert natürliche Zahlen
ha, hb                          Sind die Voraussetzungen des Satzes
∣                               Steht für Teilbarkeit
by                              Beginnt den eigentlichen Beweis
obtain                          Extrahiert Informationen aus einer Voraussetzung
use                             Gibt einen Existenzzeugen an
omega                           Löst arithmetische Ziele automatisch


Was beweist Lean konkret?

Aus der Teilbarkeit folgt:  a=2k, b=2la=2k, b=2l
Damit gilt:                 a+b = 2k+2l = 2(k+l)a+b = 2k+2l = 2(k+l)
Also ist die Summe ebenfalls gerade.

Für die Live-Demo:
Entferne omega => zeigt, dass Lean noch nen offenen Beweisschritt hat.
Ersetze 'use k + l' durch 'use k' => zeigt, dass der Beweis fehlschlägt.
=> Omega ist kein bloßes Raten, sondern ein automatisierter Taktik-Schritt für lineare Arithmetik.
-/
theorem sum_of_even_is_even (a b : Nat)
    (ha : 2 ∣ a)
    (hb : 2 ∣ b) :
    2 ∣ a + b := by

  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb

  use k + l

  omega

--------------------------------------------------------------

/-
  DEMO #2
zwei wichtige Funktionen von Lean demonstriert:
1. Automatisierung: omega kann die arithmetische Aussage selbstständig beweisen.
2. Bibliotheksnutzung: Mit Nat.add_comm wird auf einen bereits bewiesenen mathematischen Satz zurückgegriffen.
==> Besonders wichtig: Einmal bewiesene mathematische Aussagen können als Bausteine für weitere Beweise verwendet werden.
-/

theorem addition_commutativity (a b : Nat) :
    a + b = b + a := by
  omega

/-
  Alternative mit vorhandenem Mathematischem Satz:
-/
theorem addition_commutativity' (a b : Nat) :
    a + b = b + a := by
  exact Nat.add_comm a b  -- entstammt den Umfangreichen Libs
/-
  Absichtlich falscher Satz:
-/
#guard_msgs (error) in
theorem addition_commutativity_wrong (a b : Nat) :
    a + b = a := by
  omega --wird durch Lean zurückgewiesen -> Demo der Rolle des Kernel-Prüf-Dingsdas

--------------------------------------------------------------

/-
  DEMO #3
Was wird hier demonstriert?
- Umgang mit logischen Voraussetzungen.
- Verwendung von False als Widerspruch.
- Automatische mathematische Schlussfolgerungen.
- Formale Überprüfung statt intuitiver Argumentation.

Frage fürs Publikum?: "Warum kann es keine solche natürliche Zahl geben?"
=> Die kleinste natürliche Zahl, die größer als 0 ist, ist 1. Damit kann sie nicht gleichzeitig kleiner als 1 sein.
Lean überprüft diese Aussage formal.
-/
theorem no_nat_between_zero_and_one (n : Nat)
    (h1 : 0 < n)
    (h2 : n < 1) :
    False := by
  omega
