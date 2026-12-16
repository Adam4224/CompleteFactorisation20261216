module

public import EllipticClassNumberTarget
public import Mathlib.Data.Nat.Totient

@[expose] public section

/-! Astra 6.2. Reduced-form injection for ordinary elliptic traces with
order coprime to a fixed prime. -/
noncomputable section
namespace EllipticOrdinarySecondaryForms
open Finset Real EllipticReducedKronecker EllipticTraceExceptions FastEllipticPublished
open scoped Classical BigOperators
set_option maxHeartbeats 4000000

/-- The integer in `(−a,a]` congruent to `2u−t` modulo `2a`. -/
def middle (a u t : ℕ) : ℤ := (a:ℤ) - ((a:ℤ) - (2*(u:ℤ)-(t:ℤ))) % (2*(a:ℤ))

lemma middle_eq (a u t : ℕ) :
    middle a u t=2*(u:ℤ)-(t:ℤ)+2*(a:ℤ)*(((a:ℤ)-(2*(u:ℤ)-(t:ℤ)))/(2*(a:ℤ))) := by
  have e:=Int.emod_add_mul_ediv ((a:ℤ)-(2*(u:ℤ)-(t:ℤ))) (2*(a:ℤ))
  unfold middle
  linarith only [e]

lemma middle_bounds {a u t : ℕ} (a0 : 0<a) : -(a:ℤ)<middle a u t ∧ middle a u t≤a := by
  have ap : (0:ℤ)<2*(a:ℤ) := by exact_mod_cast (show 0<2*a by omega)
  have b0 := Int.emod_nonneg ((a:ℤ)-(2*(u:ℤ)-(t:ℤ))) ap.ne'
  have b1 := Int.emod_lt_of_pos ((a:ℤ)-(2*(u:ℤ)-(t:ℤ))) ap
  unfold middle
  omega

lemma middle_injective {a u v t : ℕ} (uA : u<a) (vA : v<a)
    (h : middle a u t=middle a v t) : u=v := by
  let k : ℤ := ((a:ℤ)-(2*(u:ℤ)-(t:ℤ)))/(2*(a:ℤ))
  let l : ℤ := ((a:ℤ)-(2*(v:ℤ)-(t:ℤ)))/(2*(a:ℤ))
  have eq : 2*(u:ℤ)-(t:ℤ)+2*(a:ℤ)*k=2*(v:ℤ)-(t:ℤ)+2*(a:ℤ)*l :=
    (middle_eq a u t).symm.trans (h.trans (middle_eq a v t))
  have eq' : (u:ℤ)+(a:ℤ)*k=(v:ℤ)+(a:ℤ)*l := by linarith only [eq]
  have mods := congrArg (fun z : ℤ=>z%(a:ℤ)) eq'
  simp only [Int.add_emod,Int.mul_emod_right,zero_add,add_zero,Int.emod_emod] at mods
  have ub : (u:ℤ)<(a:ℤ) := by exact_mod_cast uA
  have vb : (v:ℤ)<(a:ℤ) := by exact_mod_cast vA
  simpa only [Int.emod_eq_of_lt (Int.natCast_nonneg _) ub,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) vb,Int.natCast_inj] using mods

def form (q a u t : ℕ) : Form :=
  let b:=middle a u t
  ((a:ℤ),b,(b^2-(t:ℤ)^2+4*(q:ℤ))/(4*(a:ℤ)))

lemma form_reduced {q a u t : ℕ} (a0 : 0<a)
    (tq : t*t≤q) (aq : 4*a*a<3*q)
    (cong : (a:ℤ) ∣ (u:ℤ)^2-(t:ℤ)*(u:ℤ)+(q:ℤ)) :
    reduced ((t:ℤ)^2-4*(q:ℤ)) (form q a u t) ∧ weight (form q a u t)=1/2 := by
  let b:=middle a u t
  let k:=((a:ℤ)-(2*(u:ℤ)-(t:ℤ)))/(2*(a:ℤ))
  let num:=b^2-(t:ℤ)^2+4*(q:ℤ)
  let c:=num/(4*(a:ℤ))
  have bt : b=2*(u:ℤ)-(t:ℤ)+2*(a:ℤ)*k := middle_eq _ _ _
  obtain ⟨v,hv⟩ := cong
  have d : 4*(a:ℤ) ∣ num := by
    refine ⟨v+k*(2*(u:ℤ)-(t:ℤ)+(a:ℤ)*k),?_⟩
    dsimp only [num]
    rw [bt]
    linear_combination 4*hv
  have ce : 4*(a:ℤ)*c=num := by
    dsimp only [c]
    rw [mul_comm,Int.ediv_mul_cancel d]
  have ap : (0:ℤ)<a := by exact_mod_cast a0
  have t2 : (t:ℤ)^2≤q := by exact_mod_cast (show t^2≤q by simpa only [pow_two] using tq)
  have a2 : 4*(a:ℤ)*(a:ℤ)<3*(q:ℤ) := by exact_mod_cast aq
  have ac : (a:ℤ)<c := by
    by_contra h
    have le : c≤a := le_of_not_gt h
    have bound := mul_le_mul_of_nonneg_left le (show 0≤4*(a:ℤ) by positivity)
    dsimp only [num] at ce
    linarith only [ce,bound,t2,a2,sq_nonneg b]
  obtain ⟨bl,bh⟩ := middle_bounds (u:=u) (t:=t) a0
  have ab : |b|≤(a:ℤ) := abs_le.mpr ⟨bl.le,bh⟩
  have border : |b|=(a:ℤ) ∨ (a:ℤ)=c → 0≤b := by
    rintro (e|e)
    · by_contra h
      have hp : b<0 := lt_of_not_ge h
      rw [abs_of_neg hp] at e
      linarith only [bl,e]
    · exact (ac.ne e).elim
  have discEq : disc (form q a u t)=(t:ℤ)^2-4*(q:ℤ) := by
    change b^2-4*(a:ℤ)*c=_
    dsimp only [num] at ce
    linarith only [ce]
  refine ⟨⟨discEq,ap,ac.le,ab,border⟩,?_⟩
  change (if (a:ℤ)=c ∧ b=(a:ℤ) then 1/6 else if (a:ℤ)=c ∧ b=0 then 1/4 else 1/2)=_
  simp only [ac.ne,false_and,ite_false]

lemma form_injective {q a a' u v t : ℕ} (uA : u<a) (vA : v<a')
    (h : form q a u t=form q a' v t) : a=a' ∧ u=v := by
  have same : a=a' := by
    have g := congrArg Prod.fst h
    change (a:ℤ)=(a':ℤ) at g
    exact_mod_cast g
  subst a'
  exact ⟨rfl,middle_injective uA vA (congrArg (fun z : Form=>z.2.1) h)⟩

/-- The first positive representative of the prescribed trace progression. -/
def start (q a u : ℕ) : ℕ := (((u:ZMod a)+(q:ZMod a)*(u:ZMod a)⁻¹-1).val)+1

lemma start_pos (q a u : ℕ) : 0<start q a u := by unfold start; omega

lemma start_le {q a u : ℕ} (a0 : 0<a) : start q a u≤a := by
  letI : NeZero a := ⟨a0.ne'⟩
  unfold start
  have h:=ZMod.val_lt ((u:ZMod a)+(q:ZMod a)*(u:ZMod a)⁻¹-1)
  omega

/-- The pair of successive terms has difference `a`. -/
def trace (q r a u j : ℕ) : ℕ :=
  let t:=start q a u+a*(2*j)
  if r∣q+1-t then t+a else t

lemma trace_bounds (q r a u j : ℕ) :
    start q a u+a*(2*j)≤trace q r a u j ∧ trace q r a u j≤start q a u+a*(2*j)+a := by
  dsimp only [trace]
  by_cases h : r∣q+1-(start q a u+a*(2*j))
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

lemma trace_pos (q r a u j : ℕ) : 0<trace q r a u j :=
  (start_pos q a u).trans_le ((Nat.le_add_right _ _).trans (trace_bounds q r a u j).1)

lemma trace_le {q r a u j L : ℕ} (a0 : 0<a) (jL : j<L/(2*a)) : trace q r a u j≤L := by
  have b := (trace_bounds q r a u j).2
  have s := start_le (q:=q) (u:=u) a0
  have mul : a*(2*j+2)≤L := by
    calc
      _ = (2*a)*(j+1) := by ring
      _ ≤ (2*a)*(L/(2*a)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ L := Nat.mul_div_le _ _
  have eq : a*(2*j+2)=a*(2*j)+2*a := by ring
  rw [eq] at mul
  omega

lemma trace_coprime {q r a u j L : ℕ} (rP : r.Prime) (a0 : 0<a) (ar : ¬r∣a)
    (jL : j<L/(2*a)) (Lq : L≤q) : (q+1-trace q r a u j).Coprime r := by
  let lo:=start q a u+a*(2*j)
  have le := (trace_le (q:=q) (r:=r) (u:=u) a0 jL).trans Lq
  rw [Nat.coprime_comm,rP.coprime_iff_not_dvd]
  unfold trace at le ⊢
  change (if r∣q+1-lo then lo+a else lo)≤q at le
  change ¬r∣q+1-(if r∣q+1-lo then lo+a else lo)
  by_cases h : r∣q+1-lo
  · simp only [if_pos h] at le ⊢
    intro bad
    have diff := Nat.dvd_sub h bad
    have eq : q+1-lo-(q+1-(lo+a))=a := by omega
    exact ar (eq ▸ diff)
  · simpa only [if_neg h] using h

lemma trace_injective {q r a u : ℕ} (a0 : 0<a) : Function.Injective (trace q r a u) := by
  intro i j eq
  by_contra h
  have auxiliary (k l : ℕ) (kl : k<l) : trace q r a u k<trace q r a u l := by
    have gap : 2*k+2≤2*l := by omega
    have expand : a*(2*k+2)=a*(2*k)+2*a := by ring
    have mul := Nat.mul_le_mul_left a gap
    rw [expand] at mul
    have ku := (trace_bounds q r a u k).2
    have ll := (trace_bounds q r a u l).1
    omega
  rcases lt_or_gt_of_ne h with h'|h'
  · exact (auxiliary i j h').ne eq
  · exact (auxiliary j i h').ne eq.symm

lemma trace_congruence {q r a u j : ℕ} (a0 : 0<a) (ua : u.Coprime a) :
    (a:ℤ) ∣ (u:ℤ)^2-(trace q r a u j:ℤ)*(u:ℤ)+(q:ℤ) := by
  letI : NeZero a := ⟨a0.ne'⟩
  let z : ZMod a := (u:ZMod a)+(q:ZMod a)*(u:ZMod a)⁻¹-1
  have zv : (z.val:ZMod a)=z := ZMod.natCast_zmod_val z
  have s : (start q a u:ZMod a)=z+1 := by
    change ((z.val+1:ℕ):ZMod a)=z+1
    rw [Nat.cast_add,Nat.cast_one,zv]
  have eq : (trace q r a u j:ZMod a)=z+1 := by
    dsimp only [trace]
    split <;> simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,s]
  have inv := ZMod.inv_mul_of_unit (u:ZMod a) ((ZMod.isUnit_iff_coprime u a).mpr ua)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mp
  simp only [Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,eq]
  dsimp only [z]
  linear_combination -(q:ZMod a)*inv

lemma order_discriminant {q t : ℕ} (tq : t≤q) :
    discriminant q (q+1-t)=(t:ℤ)^2-4*(q:ℤ) := by
  unfold discriminant EllipticTraceExceptions.trace
  rw [Nat.cast_sub (show t≤q+1 by omega),Nat.cast_add,Nat.cast_one]
  ring

end EllipticOrdinarySecondaryForms
set_option linter.hashCommand false in
#print axioms EllipticOrdinarySecondaryForms.form_reduced
set_option linter.hashCommand false in
#print axioms EllipticOrdinarySecondaryForms.trace_congruence
