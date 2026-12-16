module

public import LiteralPhysicalFieldData
public import LiteralLiftWidth

@[expose] public section

/-! Astra 6.2. Coefficient growth for the actual Horner reduction and
left-to-right field product. The width bound is linear in the number of
weighted atoms. No algebraic-closure height estimate is needed here. -/
namespace BitArchiveProductCost
open LiteralPublicOrder

def mass : Word→ℕ
  | [] => 0
  | a::p => a.natAbs+mass p

theorem add_mass (p q : Word) : mass (add p q)≤mass p+mass q := by
  induction p generalizing q with
  | nil => simp [add,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [add,mass]
    | cons b q =>
      simp only [add,mass]
      have h := Int.natAbs_add_le a b
      have next := ih q
      omega

theorem scale_mass (a : ℤ) (p : Word) : mass (scale a p)=a.natAbs*mass p := by
  induction p with
  | nil => simp [scale,mass]
  | cons b p ih =>
    change (a*b).natAbs+mass (scale a p)=a.natAbs*(b.natAbs+mass p)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem convolve_mass (p q : Word) : mass (convolve p q)≤mass p*mass q := by
  induction p with
  | nil => simp [convolve,mass]
  | cons a p ih =>
    refine (add_mass (scale a q) (0::convolve p q)).trans ?_
    simp only [scale_mass,mass,Int.natAbs_zero,zero_add,Nat.add_mul]
    exact Nat.add_le_add_left ih _

private theorem tail_bounds (p : Word) :
    mass p.dropLast≤mass p ∧ (p.getLast?.getD 0).natAbs≤mass p := by
  induction p with
  | nil => decide
  | cons a p ih =>
    cases p with
    | nil => simp [mass]
    | cons b p =>
      change a.natAbs+mass (b::p).dropLast≤a.natAbs+mass (b::p) ∧
        ((b::p).getLast?.getD 0).natAbs≤a.natAbs+mass (b::p)
      exact ⟨Nat.add_le_add_left ih.1 _,ih.2.trans (Nat.le_add_left _ _)⟩

theorem step_mass (low p : Word) (a : ℤ) :
    mass (step low p a)≤a.natAbs+(1+mass low)*mass p := by
  refine (add_mass _ _).trans ?_
  simp only [mass,scale_mass,Int.natAbs_neg]
  have tails := tail_bounds p
  have mul := Nat.mul_le_mul_right (mass low) tails.2
  rw [Nat.add_mul,one_mul,Nat.mul_comm (mass low)]
  omega

private theorem replicated_zero (n : ℕ) : mass (List.replicate n (0:ℤ))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,mass,ih]

theorem reduce_mass (low v : Word) :
    mass (reduce low v)≤(1+mass low)^v.length*mass v := by
  induction v with
  | nil => simp [reduce,replicated_zero,mass]
  | cons a v ih =>
    let R := 1+mass low
    have ge : 1≤R := by dsimp [R];omega
    have small : a.natAbs≤R^(v.length+1)*a.natAbs :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<R))
    refine (step_mass low _ a).trans ?_
    change a.natAbs+R*mass (reduce low v)≤R^(v.length+1)*(a.natAbs+mass v)
    rw [Nat.mul_add]
    apply Nat.add_le_add small
    calc
      _ ≤ R*(R^v.length*mass v) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ'];ring

private theorem convolve_len (p q : Word) : (convolve p q).length≤p.length+q.length := by
  induction p with
  | nil => simp [convolve]
  | cons x p ih =>
    simp only [convolve,add_length,scale,List.length_map,List.length_cons]
    exact max_le (by omega) (by omega)

theorem multiply_mass (low p q : Word) (hp : p.length≤low.length) (hq : q.length≤low.length) :
    mass (multiply low p q)≤(1+mass low)^(2*low.length)*(mass p*mass q) := by
  refine (reduce_mass low _).trans (Nat.mul_le_mul ?_ (convolve_mass p q))
  exact Nat.pow_le_pow_right (by omega) ((convolve_len p q).trans (by omega))

/-- For b-bit scaled atom masses and a d-bit per-product growth
allowance, each prefix adds at most b+d bits. -/
theorem fold_mass (low : Word) (pos : 0<low.length) (args : List Word) (leaf overhead : ℕ)
    (leaves : ∀q∈args,q.length≤low.length ∧ mass q≤2^leaf)
    (modulus_fit : (1+mass low)^(2*low.length)≤2^overhead) (start : Word)
    (w : ℕ) (width : start.length=low.length) (entry : mass start≤2^w) :
    mass (args.foldl (multiply low) start)≤2^(w+args.length*(leaf+overhead)) := by
  induction args generalizing start w with
  | nil => simpa using entry
  | cons a as ih =>
    have la := leaves a (List.mem_cons_self)
    have result := (multiply_mass low start a width.le la.1).trans
      (Nat.mul_le_mul modulus_fit (Nat.mul_le_mul entry la.2))
    have interim : mass (multiply low start a)≤2^(w+(leaf+overhead)) := by
      convert result using 1
      rw [pow_add,pow_add]
      ring
    have next := ih (fun q mem=>leaves q (List.mem_cons_of_mem _ mem))
      (multiply low start a) (w+(leaf+overhead)) (reduce_length low _ pos) interim
    simpa only [List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_right_comm,Nat.add_comm]
      using next

private theorem initial_mass (n : ℕ) (a : ℤ) : mass (initial n a)≤a.natAbs := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => simp [initial,mass,replicated_zero]

private theorem word_copies (w : MainInternalRequestLoop.Word) (e : ℕ) :
    ((w.map (fun a=>List.replicate e a)).flatten).length=w.length*e := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_replicate,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem copies_count (rs : PrivateWordProduct.Records) :
    (LiteralPhysicalFieldData.copies rs).length=(rs.map fun r=>r.2.length*r.1.2).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (((r.2.map fun a=>List.replicate r.1.2 a).flatten)++LiteralPhysicalFieldData.copies rs).length=_
    rw [List.length_append,word_copies,ih]
    simp only [List.map_cons,List.sum_cons]

theorem copies_le (rs : PrivateWordProduct.Records) (b : ℕ) (fit : ∀r∈rs,r.1.2≤b) :
    (LiteralPhysicalFieldData.copies rs).length≤(rs.map (fun r=>r.2.length)).sum*b := by
  rw [copies_count]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (fit _ (List.mem_cons_self)))
      (ih (fun q h=>fit q (List.mem_cons_of_mem _ h)))

theorem exponent_mass (fs : SmallPart.Factors) (base : ∀u∈fs,2≤u.1) :
    2^(fs.map Prod.snd).sum≤SmallPart.value fs := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    obtain ⟨p,e⟩ := a
    simp only [List.map_cons,List.sum_cons,SmallPart.value,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (base (p,e) (List.mem_cons_self)) _)
      (ih (fun u h=>base u (List.mem_cons_of_mem _ h)))

/-- On each actual successful private descent, multiplicities add at
most the binary length of the launched norm. -/
theorem reached_copies {N : ℕ} (T : ℕ→Type)
    (search : (p : ℕ)→T p→MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word)
    (fs : SmallPart.Factors) (bits : PrivateFactorSearchLoop.Coins T fs)
    (rs : PrivateWordProduct.Records) (success : PrivateFactorSearchLoop.run T search fs bits=.row rs)
    (base : ∀pe∈fs,2≤pe.1) :
    (LiteralPhysicalFieldData.copies rs).length≤(rs.map (fun r=>r.2.length)).sum*(SmallPart.value fs).size := by
  have labels := PrivateFactorSearchLoop.recorded T search fs bits rs success
  have total := Nat.lt_size.mpr (exponent_mass fs base)
  apply copies_le
  intro r hr
  have pair : r.1∈fs := labels ▸ List.mem_map_of_mem (f := Prod.fst) hr
  have mem : r.1.2∈fs.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) pair
  have bound := List.single_le_sum (fun n _=>Nat.zero_le n) _ mem
  exact bound.trans total.le

theorem product_mass (low : Word) (pos : 0<low.length) (args : List Word) (b : ℕ)
    (bound : ∀q∈args,q.length≤low.length ∧ mass q≤2^b) :
    mass (LiteralPhysicalFieldData.product low args)≤
      2^(args.length*(b+2*low.length*(1+mass low).size)) := by
  have power := Nat.pow_le_pow_left ((Nat.lt_size_self (1+mass low)).le) (2*low.length)
  rw [←pow_mul,Nat.mul_comm (1+mass low).size] at power
  have start : mass (initial low.length 1)≤2^0 := by simpa using initial_mass low.length 1
  simpa only [zero_add,LiteralPhysicalFieldData.product] using fold_mass low pos args b _ bound power
    (initial low.length 1) 0 (initial_length _ _) start

/-- Both actual integral products expanded by the public field backend.
The bound counts every copy of every weighted atom in the selected rows. -/
theorem reached_products {N n : ℕ} (P : NativeInitializedField.Proposal N n)
    (rs : PrivateWordProduct.Records) (b : ℕ) (leading : P.A.natAbs≤2^b)
    (fits : ∀a∈LiteralPhysicalFieldData.copies rs,
      P.A.natAbs*(P.A.natAbs*a.point.1+a.point.2)≤2^b) :
    let low := LiteralPhysicalFieldData.low P
    let nCopies := (LiteralPhysicalFieldData.copies rs).length
    let cost := nCopies*(b+2*low.length*(1+mass low).size)
    mass (LiteralPhysicalFieldData.products P rs).1≤2^cost ∧
      mass (LiteralPhysicalFieldData.products P rs).2≤2^cost := by
  let low := LiteralPhysicalFieldData.low P
  have len : low.length=n+2 := LiteralPhysicalFieldData.width P
  have pos : 0<low.length := by omega
  constructor
  · apply (product_mass low pos _ b ?_).trans_eq
    · rw [List.length_map]
    · intro q h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      refine ⟨by simp [LiteralPhysicalFieldData.atomWord,scale,len],?_⟩
      simpa [scale_mass,LiteralPhysicalFieldData.atomWord,mass,Int.natAbs_mul,Nat.mul_add] using fits a ha
  · apply (product_mass low pos _ b ?_).trans_eq
    · rw [List.length_map]
    · intro q h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact ⟨(initial_length _ _).le,(initial_mass _ _).trans leading⟩

end BitArchiveProductCost
