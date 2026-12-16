module

public import ConcretePrivateRow

@[expose] public section

/-! Astra 6.2. The integer basis is the actual Hermite reduction of the
finite generators. Both coordinates are accumulated using extended gcd. -/
namespace PrivateProductHNF
open ConcretePrivateMultiplier
set_option maxHeartbeats 3000000

variable {d : ℤ}

def realCoord : Zsqrtd d →ₗ[ℤ] ℤ where
  toFun z := z.re
  map_add' _ _ := rfl
  map_smul' n z := by simp

def imagCoord : Zsqrtd d →ₗ[ℤ] ℤ where
  toFun z := z.im
  map_add' _ _ := rfl
  map_smul' n z := by simp

def lattice (xs : List (Zsqrtd d)) : Submodule ℤ (Zsqrtd d) :=
  Submodule.span ℤ {z | z∈xs}

theorem generator {xs : List (Zsqrtd d)} {z : Zsqrtd d} (h : z∈xs) :
    z∈lattice xs := Submodule.subset_span h

def merge (f : Zsqrtd d →ₗ[ℤ] ℤ) (u v : Zsqrtd d) : Zsqrtd d :=
  Int.gcdA (f u) (f v) • u + Int.gcdB (f u) (f v) • v

def gcdVector (f : Zsqrtd d →ₗ[ℤ] ℤ) : List (Zsqrtd d) → Zsqrtd d
  | [] => 0
  | v::vs => merge f v (gcdVector f vs)

theorem coord_merge (f : Zsqrtd d →ₗ[ℤ] ℤ) (u v : Zsqrtd d) :
    f (merge f u v) = (Int.gcd (f u) (f v):ℤ) := by
  simp only [merge,map_add,map_smul,smul_eq_mul]
  rw [Int.gcd_eq_gcd_ab]
  ring

theorem gcd_mem (f : Zsqrtd d →ₗ[ℤ] ℤ) (xs : List (Zsqrtd d))
    (L : Submodule ℤ (Zsqrtd d)) (hx : ∀x∈xs,x∈L) : gcdVector f xs∈L := by
  induction xs with
  | nil => exact L.zero_mem
  | cons x xs ih =>
    exact L.add_mem (L.smul_mem _ (hx _ (List.mem_cons_self)))
      (L.smul_mem _ (ih fun y hy => hx _ (List.mem_cons_of_mem _ hy)))

theorem gcd_nonnegative (f : Zsqrtd d →ₗ[ℤ] ℤ) (xs : List (Zsqrtd d)) :
    0≤f (gcdVector f xs) := by
  cases xs with
  | nil => simp [gcdVector]
  | cons x xs =>
    rw [gcdVector,coord_merge]
    exact Int.natCast_nonneg _

theorem gcd_divides (f : Zsqrtd d →ₗ[ℤ] ℤ) (xs : List (Zsqrtd d)) :
    ∀x∈xs, f (gcdVector f xs)∣f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rw [gcdVector,coord_merge]
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (ih _ hy)

theorem gcd_positive (f : Zsqrtd d →ₗ[ℤ] ℤ) {xs : List (Zsqrtd d)}
    {x : Zsqrtd d} (hx : x∈xs) (xn : f x≠0) : 0<f (gcdVector f xs) := by
  have gn := gcd_nonnegative f xs
  by_contra! h
  have e : f (gcdVector f xs)=0 := le_antisymm h gn
  have dvd := gcd_divides f xs x hx
  rw [e,zero_dvd_iff] at dvd
  exact xn dvd

def subtract (v x : Zsqrtd d) : Zsqrtd d := x - (x.im / v.im) • v

theorem subtract_im {x v : Zsqrtd d} (h : v.im∣x.im) :
    (subtract v x).im=0 := by
  have div := Int.ediv_mul_cancel h
  simp [subtract,div]

def vertical (xs : List (Zsqrtd d)) := gcdVector imagCoord xs

def horizontal (xs : List (Zsqrtd d)) := gcdVector realCoord (xs.map (subtract (vertical xs)))

def adjust (xs : List (Zsqrtd d)) : Zsqrtd d :=
  vertical xs - ((vertical xs).re / (horizontal xs).re) • horizontal xs

theorem vertical_dvd {xs : List (Zsqrtd d)} {x : Zsqrtd d} (hx : x∈xs) :
    (vertical xs).im∣x.im := gcd_divides imagCoord xs x hx

theorem horizontal_im (xs : List (Zsqrtd d)) : (horizontal xs).im=0 := by
  let L : Submodule ℤ (Zsqrtd d) := LinearMap.ker imagCoord
  apply (LinearMap.mem_ker (f:=imagCoord)).mp
  apply gcd_mem _ _ L
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact subtract_im (vertical_dvd hv)

theorem horizontal_pos {xs : List (Zsqrtd d)} (rank : ∃x∈xs,x.im=0 ∧ x.re≠0) :
    0<(horizontal xs).re := by
  obtain ⟨x,hx,h0,hn⟩ := rank
  have hmem : subtract (vertical xs) x∈xs.map (subtract (vertical xs)) := List.mem_map_of_mem hx
  have hsub : subtract (vertical xs) x=x := by simp [subtract,h0]
  rw [hsub] at hmem
  exact gcd_positive realCoord hmem hn

theorem vertical_pos {xs : List (Zsqrtd d)} (rank : ∃x∈xs,x.im≠0) : 0<(vertical xs).im := by
  obtain ⟨x,hx,hn⟩ := rank
  exact gcd_positive imagCoord hx hn

theorem span_pair_iff {z w x : Zsqrtd d} :
    x∈lattice [z,w] ↔ ∃i j : ℤ,x=i • z+j • w := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun a _ => ∃ i j : ℤ, a = i • z + j • w) ?_ ?_ ?_ ?_ hx
    · intro a ha
      simp only [Set.mem_setOf_eq,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact ⟨1,0,by simp⟩
      · exact ⟨0,1,by simp⟩
    · exact ⟨0,0,by simp⟩
    · rintro a b _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
      exact ⟨i+k,j+l,by simp only [add_smul]; abel⟩
    · rintro a _ _ ⟨i,j,rfl⟩
      exact ⟨a*i,a*j,by simp only [smul_add,mul_smul]⟩
  · rintro ⟨i,j,rfl⟩
    exact (lattice [z,w]).add_mem
      ((lattice [z,w]).smul_mem _ (generator (by simp)))
      ((lattice [z,w]).smul_mem _ (generator (by simp)))

theorem span_eq (xs : List (Zsqrtd d)) :
    lattice xs=lattice [horizontal xs,adjust xs] := by
  let v := vertical xs
  let h := horizontal xs
  let a := adjust xs
  let L := lattice xs
  have vm : v∈L := gcd_mem imagCoord xs L (fun _ hx=>generator hx)
  have hm : h∈L := by
    apply gcd_mem realCoord _ L
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact L.sub_mem (generator hx) (L.smul_mem _ vm)
  have am : a∈L := L.sub_mem vm (L.smul_mem _ hm)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    have hx' : x∈xs := hx
    let y := subtract v x
    have hz : y.im=0 := subtract_im (vertical_dvd hx')
    have hr : h.re∣y.re := gcd_divides realCoord _ _ (List.mem_map_of_mem hx')
    obtain ⟨i,hi⟩ := hr
    have hy : y=i • h := by
      apply Zsqrtd.ext
      · simpa [mul_comm] using hi
      · simp [hz,h,horizontal_im]
    let j := x.im/v.im
    let b := v.re/h.re
    have ha : v=a+b • h := by
      change v=v-b • h+b • h
      abel
    have eq : x=y+j • v := by
      change x=x-j • v+j • v
      abel
    apply span_pair_iff.mpr
    refine ⟨i+j*b,j,?_⟩
    rw [eq,hy,ha,smul_add,add_smul,mul_smul]
    abel
  · apply Submodule.span_le.mpr
    intro x hx
    have hx' : x=h ∨ x=a := by simpa only [Set.mem_setOf_eq,List.mem_cons,List.not_mem_nil,or_false] using hx
    rcases hx' with rfl|rfl
    · exact hm
    · exact am

theorem determinant (xs : List (Zsqrtd d)) :
    index (horizontal xs) (adjust xs)=(horizontal xs).re*(vertical xs).im := by
  simp [index,adjust,horizontal_im]

end PrivateProductHNF

set_option linter.hashCommand false in
#print axioms PrivateProductHNF.span_eq
