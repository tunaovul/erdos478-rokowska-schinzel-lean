import Erdos478RS

/-! Checks that `Erdos478RS.rokowska_schinzel` proves `Erdos478RS.statement` and prints the axioms
the proof depends on. -/

theorem check : Erdos478RS.statement := Erdos478RS.rokowska_schinzel

#print axioms check
