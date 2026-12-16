module

public import BitTapeGenusDraw

@[expose] public section

namespace BitTape.Genus.Sample
open BitXCode (T num)
open TreeIO (word)
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem fill (n p a w y : List Bool) (len : w.length=8*n.length) :
    Run .count (st n p [] [] a y) .restore
      (st [] p [] [] (n.reverse++a) ((word (.bits w)).reverse++y)) w (34*n.length+1) := by
  rw [code]
  induction n generalizing a w y with
  | nil =>
    simp at len
    subst w
    exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons b n ih =>
    let u := w.take 8
    let v := w.drop 8
    simp only [List.length_cons] at len
    have lu : u.length=8 := by simp [u];omega
    have lv : v.length=8*n.length := by simp [v];omega
    have t : Run .count (st (b::n) p [] [] a y) (.read 8)
        (st n p [] [] (b::a) y) [] 1 := .one false rfl rfl (by intro i;cases i <;> rfl)
    have h : u.length<9 := by omega
    have g := eight n p (b::a) u y h
    rw [show (⟨u.length,h⟩:Fin 9)=8 by exact Fin.ext lu] at g
    have z := (t.trans g).trans (ih _ v _ lv)
    have e : w=u++v := (List.take_append_drop 8 w).symm
    rw [e,cat,List.reverse_cons]
    simp only [List.reverse_append,List.append_assoc,List.singleton_append,List.nil_append] at z ⊢
    exact z.mono (by simp [lu];omega)

theorem restore (n p a y : List Bool) :
    Run .restore (st n p [] [] a y) .reverse (st (a.reverse++n) p [] [] [] y) [] (a.length+1) := by
  induction a generalizing n with
  | nil => exact .single false rfl
  | cons b a ih =>
    have t : Run .restore (st n p [] [] (b::a) y) .restore (st (b::n) p [] [] a y) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (t.trans (ih _)).mono (by simp;omega)

theorem rev (n p x y : List Bool) :
    Run .reverse (st n p x [] [] y) .load (st n p (y.reverse++x) [] [] []) [] (y.length+1) := by
  induction y generalizing x with
  | nil => exact .single false rfl
  | cons b y ih =>
    have t : Run .reverse (st n p x [] [] (b::y)) .reverse (st n p (b::x) [] [] y) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (t.trans (ih _)).mono (by simp;omega)

theorem load (n p x a : List Bool) :
    Run .load (st n p x [] a []) .prepend (st n [] x [] (p.reverse++a) []) [] (p.length+1) := by
  induction p generalizing a with
  | nil => exact .single false rfl
  | cons b p ih =>
    have t : Run .load (st n (b::p) x [] a []) .load (st n p x [] (b::a) []) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (t.trans (ih _)).mono (by simp;omega)

theorem prepend (n p x a : List Bool) :
    Run .prepend (st n p x [] a []) .done
      (st n (a.reverse++p) (false::(a.reverse++x)) [true] [] []) [] (a.length+1) := by
  induction a generalizing p x with
  | nil => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons b a ih =>
    have t : Run .prepend (st n p x [] (b::a) []) .prepend (st n (b::p) (b::x) [] a []) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (t.trans (ih _ _)).mono (by simp;omega)

theorem raw (n p w : List Bool) (len : w.length=8*n.length) :
    Run .count (st n p [] [] [] []) .done
      (st n p (false::(p++word (.bits w))) [true] [] []) w (67*n.length+2*p.length+6) := by
  let y := word (.bits w)
  have d := fill n p [] w [] len
  have r := restore [] p n.reverse y.reverse
  have u := rev n p [] y.reverse
  have v := load n p y []
  have g := prepend n [] y p.reverse
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at d r u v g
  have h := (((d.trans r).trans u).trans v).trans g
  simp only [List.append_nil] at h
  have b : y.length≤4*w.length+1 := width_bits w
  exact h.mono (by omega)

end BitTape.Genus.Sample
#print axioms BitTape.Genus.Sample.raw
