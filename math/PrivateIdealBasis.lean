module

public import PrivateProductHNF
public import PrivateBoundedGauss

@[expose] public section

/-! Astra 6.2. Build the product basis on the literal eight generators,
identify its determinant by the ideal ConcretePrivateMultiplier.norm witness, and apply the
determinant-one bounded Gauss change to these same two vectors. -/
namespace PrivateIdealBasis
open ConcretePrivateMultiplier PrivateProductHNF
open EllipticGaussReduction EllipticReducedKronecker
open scoped Pointwise
set_option maxHeartbeats 3000000

variable {d : ℤ}

def generators (d : ℤ) (a : ℕ) (r : ℤ) : List (Zsqrtd d) :=
  [(a:Zsqrtd d),QuadraticIdeals.shift d r]

def products (xs ys : List (Zsqrtd d)) : List (Zsqrtd d) :=
  xs.flatMap fun x => ys.map fun y => x*y

theorem mem_products {xs ys : List (Zsqrtd d)} {z : Zsqrtd d} :
    z∈products xs ys ↔ ∃x∈xs,∃y∈ys,x*y=z := by
  simp only [products,List.mem_flatMap,List.mem_map]

theorem mulLattice (xs ys : List (Zsqrtd d)) :
    lattice (products xs ys)=lattice xs*lattice ys := by
  rw [lattice,lattice,lattice,Submodule.span_mul_span]
  congr 1
  ext z
  exact mem_products.trans (Set.mem_mul (s := {x | x ∈ xs}) (t := {y | y ∈ ys})).symm

theorem reprLattice (a : ℕ) (r : ℤ) (ha : (a:ℤ)∣r^2-d) :
    lattice (generators d a r)=(QuadraticIdeals.repr d a r).restrictScalars ℤ := by
  ext x
  change x∈lattice [(a:Zsqrtd d),QuadraticIdeals.shift d r] ↔ x∈QuadraticIdeals.repr d a r
  rw [span_pair_iff,QuadraticIdeals.coordinates _ _ _ ha]
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨i,?_⟩
    simp [QuadraticIdeals.shift]
    ring
  · rintro ⟨i,hi⟩
    refine ⟨i,x.im,?_⟩
    ext <;> simp [QuadraticIdeals.shift]
    linarith only [hi]

def product (d : ℤ) (a t : ℕ) (r s : ℤ) : List (Zsqrtd d) :=
  products (generators d a r) (products (generators d t s) (generators d t s))

theorem productLattice (a t : ℕ) (r s : ℤ) (ha : (a:ℤ)∣r^2-d) (ht : (t:ℤ)∣s^2-d) :
    lattice (product d a t r s)=
      (QuadraticIdeals.repr d a r * QuadraticIdeals.repr d t s^2).restrictScalars ℤ := by
  simp only [product,mulLattice,reprLattice _ _ ha,reprLattice _ _ ht,pow_two,
    Ideal.restrictScalars_mul]

theorem product_rank (a t : ℕ) (r s : ℤ) (ha : 0<a) (ht : 0<t) :
    (∃x∈product d a t r s,x.im≠0) ∧
      (∃x∈product d a t r s,x.im=0 ∧ x.re≠0) := by
  let v : Zsqrtd d := (t:Zsqrtd d)*(t:Zsqrtd d)
  have vm : v∈products (generators d t s) (generators d t s) :=
    mem_products.mpr ⟨(t:Zsqrtd d),by simp [generators],(t:Zsqrtd d),by simp [generators],rfl⟩
  refine ⟨⟨QuadraticIdeals.shift d r*v, mem_products.mpr
    ⟨QuadraticIdeals.shift d r,by simp [generators],v,vm,rfl⟩,?_⟩,
    ⟨(a:Zsqrtd d)*v,mem_products.mpr ⟨(a:Zsqrtd d),by simp [generators],v,vm,rfl⟩,?_⟩⟩
  · simp [v,QuadraticIdeals.shift,ht.ne']
  · simp [v,ha.ne',ht.ne']

theorem asIdeal {I : Ideal (Zsqrtd d)} {z w : Zsqrtd d}
    (h : lattice [z,w]=I.restrictScalars ℤ) : I=pair z w := by
  apply le_antisymm
  · intro x hx
    have hx' : x∈lattice [z,w] := h.symm ▸ hx
    obtain ⟨i,j,rfl⟩ := span_pair_iff.mp hx'
    have zs : z∈pair z w := (le_sup_left : Ideal.span {z}≤pair z w) (Ideal.subset_span (by simp))
    have ws : w∈pair z w := (le_sup_right : Ideal.span {w}≤pair z w) (Ideal.subset_span (by simp))
    exact ((pair z w).restrictScalars ℤ).add_mem (((pair z w).restrictScalars ℤ).smul_mem _ zs)
      (((pair z w).restrictScalars ℤ).smul_mem _ ws)
  · apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr
    · exact show _ ∈ I.restrictScalars ℤ from h ▸ generator (by simp)
    · exact show _ ∈ I.restrictScalars ℤ from h ▸ generator (by simp)

theorem det_dvd {I : Ideal (Zsqrtd d)} {z w x y : Zsqrtd d}
    (h : lattice [z,w]=I.restrictScalars ℤ) (hx : x∈I) (hy : y∈I) :
    index z w∣index x y := by
  obtain ⟨i,j,rfl⟩ := span_pair_iff.mp (show x∈lattice [z,w] from h.symm ▸ hx)
  obtain ⟨k,l,rfl⟩ := span_pair_iff.mp (show y∈lattice [z,w] from h.symm ▸ hy)
  refine ⟨i*l-j*k,?_⟩
  simp [index]
  ring

theorem conjugate_le_of_lattice {I : Ideal (Zsqrtd d)} {z w : Zsqrtd d}
    (h : lattice [z,w]=I.restrictScalars ℤ) :
    I*PrivateIdealNorm.conjugate I≤Ideal.span {(index z w:Zsqrtd d)} := by
  let b := index z w
  let c : Zsqrtd d := ⟨0,1⟩
  have zm : z∈I := show z∈I.restrictScalars ℤ from h ▸ generator (by simp)
  have wm : w∈I := show w∈I.restrictScalars ℤ from h ▸ generator (by simp)
  have normDvd (x y : Zsqrtd d) (hx : x∈I) (hy : y∈I) : b∣dot x y := by
    have dvd := det_dvd h hx (I.mul_mem_left c hy)
    have eq : index x (c*y)=dot x y := by simp [index,dot,c]; ring
    rwa [eq] at dvd
  have indexDvd (x y : Zsqrtd d) (hx : x∈I) (hy : y∈I) : b∣index x y :=
    det_dvd h hx hy
  have prodDvd (x y : Zsqrtd d) (hx : x∈I) (hy : y∈I) : (b:Zsqrtd d)∣star x*y := by
    obtain ⟨a,ha⟩ := normDvd x y hx hy
    obtain ⟨u,hu⟩ := indexDvd x y hx hy
    refine ⟨⟨a,u⟩,?_⟩
    rw [(conjugateProducts x y).2]
    ext <;> simp [ha,hu]
  have conjugatePair : PrivateIdealNorm.conjugate I=pair (star z) (star w) := by
    rw [asIdeal h]
    simp only [pair,PrivateIdealNorm.conjugate,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    rfl
  have witnessLeft : I*PrivateIdealNorm.conjugate I≤Ideal.span {(b:Zsqrtd d)} := by
    rw [conjugatePair,asIdeal h]
    simp only [pair,Ideal.sup_mul,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,sup_le_iff,
      Ideal.span_singleton_le_span_singleton]
    exact ⟨⟨mul_comm z (star z) ▸ prodDvd z z zm zm, mul_comm w (star z) ▸ prodDvd z w zm wm⟩,
      mul_comm z (star w) ▸ prodDvd w z wm zm,mul_comm w (star w) ▸ prodDvd w w wm wm⟩
  exact witnessLeft


theorem determinant_eq_norm {I : Ideal (Zsqrtd d)} {z w : Zsqrtd d} {n : ℤ}
    (h : lattice [z,w]=I.restrictScalars ℤ) (hp : 0< index z w) (hn : 0<n)
    (cert : PrivateIdealNorm.witness I n) : index z w=n := by
  apply Int.dvd_antisymm hp.le hn.le
  · have hle := conjugate_le_of_lattice h
    rw [cert] at hle
    apply PrivateIdealNorm.integerDiv (d:=d)
    exact Ideal.span_singleton_le_span_singleton.mp hle
  · have zm : z∈I := show z∈I.restrictScalars ℤ from h ▸ generator (by simp)
    have wm : w∈I := show w∈I.restrictScalars ℤ from h ▸ generator (by simp)
    have hz : star z∈PrivateIdealNorm.conjugate I := Ideal.mem_map_of_mem _ zm
    have hm : w*star z∈I*PrivateIdealNorm.conjugate I := Ideal.mul_mem_mul wm hz
    rw [cert,mul_comm,(conjugateProducts z w).2] at hm
    obtain ⟨i,hi⟩ := Ideal.mem_span_singleton.mp hm
    refine ⟨i.im,?_⟩
    simpa using congrArg Zsqrtd.im hi

def transform (z w : Zsqrtd d) (B : Basis) : Zsqrtd d × Zsqrtd d :=
  (B.x • z+B.y • w,B.u • z+B.v • w)

theorem transform_det (z w : Zsqrtd d) (B : Basis) :
    index (transform z w B).1 (transform z w B).2=index z w := by
  calc
    _ = index z w*(B.x*B.v-B.y*B.u) := by simp [index,transform]; ring
    _ = _ := by rw [B.det,mul_one]

theorem inverse_transform (z w : Zsqrtd d) (B : Basis) :
    transform (transform z w B).1 (transform z w B).2 (inverse B)=(z,w) := by
  apply Prod.ext <;> apply Zsqrtd.ext <;> simp [transform,inverse]
  · linear_combination z.re*B.det
  · linear_combination z.im*B.det
  · linear_combination w.re*B.det
  · linear_combination w.im*B.det

theorem transform_span (z w : Zsqrtd d) (B : Basis) :
    lattice [(transform z w B).1,(transform z w B).2]=lattice [z,w] := by
  have sub (x y : Zsqrtd d) (M : Basis) :
      lattice [(transform x y M).1,(transform x y M).2]≤lattice [x,y] := by
    apply Submodule.span_le.mpr
    intro u hu
    have hu' : u=(transform x y M).1 ∨ u=(transform x y M).2 := by
      simpa only [Set.mem_setOf_eq,List.mem_cons,List.not_mem_nil,or_false] using hu
    rcases hu' with rfl|rfl
    · exact span_pair_iff.mpr ⟨_,_,rfl⟩
    · exact span_pair_iff.mpr ⟨_,_,rfl⟩
  apply le_antisymm (sub z w B)
  have rev := sub (transform z w B).1 (transform z w B).2 (inverse B)
  rwa [inverse_transform] at rev

def rawForm (z w : Zsqrtd d) : Form := (ConcretePrivateMultiplier.norm z,2*dot z w,ConcretePrivateMultiplier.norm w)

theorem rawDisc (z w : Zsqrtd d) : disc (rawForm z w)=4*d*(index z w)^2 := by
  simp [disc,rawForm,ConcretePrivateMultiplier.norm,dot,index]
  ring

theorem norm_pos (hd : d<0) {z : Zsqrtd d} (hz : z≠0) : 0<ConcretePrivateMultiplier.norm z := by
  unfold ConcretePrivateMultiplier.norm
  by_cases hi : z.im=0
  · have hx : z.re≠0 := by
      intro h
      exact hz (Zsqrtd.ext h hi)
    rw [hi]
    nlinarith only [sq_pos_of_ne_zero hx]
  · have h := mul_pos (neg_pos.mpr hd) (sq_pos_of_ne_zero hi)
    nlinarith only [h,sq_nonneg z.re]

theorem raw_change (z w : Zsqrtd d) (B : Basis) :
    changeForm (rawForm z w) B=rawForm (transform z w B).1 (transform z w B).2 := by
  apply Prod.ext
  · simp [changeForm,rawForm,value,transform,ConcretePrivateMultiplier.norm,dot]
    ring
  · apply Prod.ext <;> simp [changeForm,rawForm,cross,value,transform,ConcretePrivateMultiplier.norm,dot] <;> ring

def entry (d : ℤ) (a t : ℕ) (r s : ℤ) : Zsqrtd d × Zsqrtd d :=
  let gen := product d a t r s
  let z := horizontal gen
  let w := adjust gen
  transform z w (PrivateBoundedGauss.reduce (rawForm z w))

theorem entry_data (hd : d<0) (I T : KalaiAcceptedIdeal.Accepted d) :
    let x := entry d I.a T.a I.r T.r
    let L := I.ideal*T.ideal^2
    lattice [x.1,x.2]=L.restrictScalars ℤ ∧
      index x.1 x.2=(I.a:ℤ)*(T.a:ℤ)^2 ∧
      -(ConcretePrivateMultiplier.norm x.1)<2*dot x.1 x.2 ∧ 2*dot x.1 x.2≤ConcretePrivateMultiplier.norm x.1 ∧
      ConcretePrivateMultiplier.norm x.1≤ConcretePrivateMultiplier.norm x.2 ∧ (ConcretePrivateMultiplier.norm x.1=ConcretePrivateMultiplier.norm x.2 → 0≤2*dot x.1 x.2) := by
  let gen := product d I.a T.a I.r T.r
  let z := horizontal gen
  let w := adjust gen
  let L := I.ideal*T.ideal^2
  let q := rawForm z w
  let B := PrivateBoundedGauss.reduce q
  let x := transform z w B
  have span : lattice [z,w]=L.restrictScalars ℤ :=
    (span_eq gen).symm.trans (productLattice I.a T.a I.r T.r I.divides T.divides)
  have rank := product_rank (d:=d) I.a T.a I.r T.r I.positive T.positive
  have detP : 0< index z w := by
    change 0< index (horizontal gen) (adjust gen)
    rw [determinant]
    exact mul_pos (horizontal_pos rank.2) (vertical_pos rank.1)
  have zN : z≠0 := by
    intro hz
    simp [hz,index] at detP
  have qpos : 0<q.1 := norm_pos hd zN
  have qdisc : disc q<0 := by
    dsimp only [q]
    rw [rawDisc]
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos detP)
  have data := PrivateBoundedGauss.canonicalChamber qpos qdisc
  have hchange := raw_change z w B
  have bind : changeForm q B=rawForm x.1 x.2 := hchange
  have hfirst := congrArg Prod.fst bind
  have hsecond := congrArg (fun f : Form=>f.2.2) bind
  have hcross := congrArg (fun f : Form=>f.2.1) bind
  change PrivateBoundedGauss.first q B=ConcretePrivateMultiplier.norm x.1 at hfirst
  change PrivateBoundedGauss.second q B=ConcretePrivateMultiplier.norm x.2 at hsecond
  change cross q B=2*dot x.1 x.2 at hcross
  have hcen := data.1
  change -PrivateBoundedGauss.first q B<cross q B ∧
    cross q B≤PrivateBoundedGauss.first q B at hcen
  rw [hfirst,hcross] at hcen
  have hord := data.2.1
  change PrivateBoundedGauss.first q B≤PrivateBoundedGauss.second q B at hord
  rw [hfirst,hsecond] at hord
  have htie := data.2.2
  change (PrivateBoundedGauss.first q B=PrivateBoundedGauss.second q B→0≤cross q B) at htie
  rw [hfirst,hsecond,hcross] at htie
  have cert : PrivateIdealNorm.witness L ((I.a:ℤ)*(T.a:ℤ)^2) := by
    simpa only [L,pow_two] using PrivateIdealNorm.multiply I.norm_witness
      (PrivateIdealNorm.multiply T.norm_witness T.norm_witness)
  have np := mul_pos (Int.natCast_pos.mpr I.positive)
    (sq_pos_of_pos (Int.natCast_pos.mpr T.positive : (0:ℤ)<T.a))
  have det := (transform_det z w B).trans (determinant_eq_norm span detP np cert)
  exact ⟨(transform_span z w B).trans span,det,hcen.1,hcen.2,hord,htie⟩

end PrivateIdealBasis

set_option linter.hashCommand false in
#print axioms PrivateIdealBasis.entry_data
