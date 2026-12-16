module

public import BitSparseScalarSlotTrace

@[expose] public section

/-! Astra 6.2. Count the actual first-success modulus search. The same
branch decisions and coefficient routines produce the same seed, including
the unsuccessful candidates before it. -/
namespace BitSparseSeedClock

open SparseBitPolynomial (Word)
open BitSparseScalarSlotTrace (Run addRun add_run mulRun mul_value mul_slots takeRun take_run
  reduceRun reduce_value reduce_slots isZeroRun is_zero_value is_zero_slots)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 19000

def degree : Word→Run (Option ℕ)
  | [] => (none,1)
  | x::xs =>
    let tail := degree xs
    ((match tail.1 with | some k => some (k+1) | none => if x=0 then none else some 0),tail.2+1)

theorem degree_run (a : Word) : degree a=(SparseBitGcd.degree? a,a.length+1) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [degree,ih,Prod.fst,Prod.snd,SparseBitGcd.degree?,List.length_cons,Nat.succ_eq_add_one]
    rfl

def rem (a b : Word) : Run Word :=
  let d := degree b
  match d.1 with
  | none => (a,d.2+1)
  | some k =>
    let f := takeRun (k+1) b
    let length := a.length
    let out := reduceRun f.1 k (length-k) a
    (out.1,d.2+f.2+(length+1)+out.2+1)

theorem rem_value (a b : Word) : (rem a b).1=SparseBitGcd.rem a b := by
  simp only [rem,degree_run,Prod.fst,SparseBitGcd.rem]
  cases SparseBitGcd.degree? b <;> simp only [take_run,Prod.fst,reduce_value]

theorem rem_slots (B : ℕ) (a b : Word) (ha : a.length≤B) (hb : b.length≤B) :
    (rem a b).2≤6*(B+1)+(B+1)*(7*(B+1)) := by
  simp only [rem,degree_run,Prod.fst,Prod.snd]
  cases hd : SparseBitGcd.degree? b with
  | none =>
    change b.length+1+1≤_
    nlinarith only [hb,Nat.zero_le B,Nat.zero_le (B*B)]
  | some k =>
    have deg : (SparseBitPolynomial.value b).degree=(k : WithBot ℕ) := (SparseBitGcd.degree_value b).symm.trans hd
    have short : k<b.length := by
      have fit := SparseBitPolynomial.value_degree b
      rw [deg] at fit
      exact WithBot.coe_lt_coe.mp fit
    let f := b.take (k+1)
    have minor : f.length≤k+1 := by simp [f]
    have count := (reduce_slots f k (a.length-k) a).trans
      (SparseBitCharges.reduce_slots f k (a.length-k) B a minor (by omega) ha)
    have cap := count.trans (Nat.mul_le_mul_right (7*(B+1)) (by omega : a.length-k+1≤B+1))
    simp only [take_run,Prod.fst,Prod.snd]
    change b.length+1+min (k+1) b.length+(a.length+1)+(reduceRun f k (a.length-k) a).2+1≤_
    omega

def gcdLoop : ℕ→Word→Word→Run Word
  | 0,_,b => (b,1)
  | n+1,a,b =>
    let z := isZeroRun a
    if z.1 then (b,z.2+1) else
      let r := rem b a
      let out := gcdLoop n r.1 a
      (out.1,z.2+r.2+out.2+1)

theorem gcd_value (n : ℕ) (a b : Word) : (gcdLoop n a b).1=SparseBitGcd.gcdLoop n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    by_cases h : SparseBitField.isZero a=true <;>
      simp [gcdLoop,SparseBitGcd.gcdLoop,is_zero_value,rem_value,ih,h]

theorem gcd_slots (n B : ℕ) (a b : Word) (ha : a.length≤B) (hb : b.length≤B) :
    (gcdLoop n a b).2≤1+n*(8*(B+1)+(B+1)*(7*(B+1))) := by
  induction n generalizing a b with
  | zero => simp [gcdLoop]
  | succ n ih =>
    have z := is_zero_slots a
    have r := rem_slots B b a hb ha
    have hr : (rem b a).1.length≤B := by
      rw [rem_value]
      exact (SparseBitCharges.rem_length b a).trans (max_le hb ha)
    have tail := ih (rem b a).1 a hr ha
    unfold gcdLoop
    dsimp only
    rw [Nat.succ_mul]
    split <;> omega

def frobenius (f : Word) : ℕ→Run Word
  | 0 => rem SparseBitSeed.Xword f
  | n+1 =>
    let x := frobenius f n
    let square := mulRun x.1 x.1
    let out := rem square.1 f
    (out.1,x.2+square.2+out.2+1)

theorem frobenius_value (f : Word) (n : ℕ) : (frobenius f n).1=SparseBitSeed.frobenius f n := by
  induction n with
  | zero => exact rem_value _ _
  | succ n ih => simp only [frobenius,Prod.fst,mul_value,rem_value,ih,SparseBitSeed.frobenius]

theorem frobenius_slots (f : Word) (w n : ℕ) (hf : f.length≤w+1)
    (hd : SparseBitGcd.degree? f=some w) : (frobenius f n).2≤(n+1)*(100*(w+1)^2) := by
  induction n with
  | zero =>
    have first := rem_slots (2*w+2) SparseBitSeed.Xword f (by change 2≤2*w+2; omega) (by omega)
    change (rem SparseBitSeed.Xword f).2≤_
    nlinarith only [first,Nat.zero_le w,Nat.zero_le (w*w)]
  | succ n ih =>
    let x := (frobenius f n).1
    have hx : x.length≤w := by dsimp only [x]; rw [frobenius_value]; exact BitSparsePrimitives.frobenius_width hd n
    have mul := (mul_slots x x).trans (SparseBitCharges.mul_slots x x)
    have mul' : (mulRun x x).2≤1+w*(4*w+2) := mul.trans (Nat.add_le_add_left (Nat.mul_le_mul hx (by omega)) 1)
    have sq : (mulRun x x).1.length≤2*w+2 := by
      rw [mul_value]
      exact (SparseBitPolynomial.length_mul x x).trans (by omega)
    have out := rem_slots (2*w+2) (mulRun x x).1 f sq (by omega)
    have step : (mulRun x x).2+(rem (mulRun x x).1 f).2+1≤100*(w+1)^2 :=
      by nlinarith only [mul',out,Nat.zero_le w,Nat.zero_le (w*w)]
    change (frobenius f n).2+(mulRun x x).2+(rem (mulRun x x).1 f).2+1≤_
    rw [Nat.add_mul,Nat.one_mul]
    omega

def test (f : Word) (i : ℕ) : Run Bool :=
  let x := frobenius f (i+1)
  let y := addRun x.1 SparseBitSeed.Xword
  let fuel := f.length
  let out := gcdLoop fuel f y.1
  let d := degree out.1
  (decide (d.1.getD 0=0),x.2+y.2+(fuel+1)+out.2+d.2+1)

theorem test_value (f : Word) (i : ℕ) : (test f i).1=
    decide (SparseBitGcd.natDegree (SparseBitGcd.gcd f
      (SparseBitPolynomial.add (SparseBitSeed.frobenius f (i+1)) SparseBitSeed.Xword))=0) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [test,decide_eq_true_eq,frobenius_value,add_run,gcd_value,degree_run,
    SparseBitGcd.natDegree,SparseBitGcd.gcd]

theorem test_slots (f : Word) (w i : ℕ) (hi : i<w/2) (hf : f.length≤w+1)
    (hd : SparseBitGcd.degree? f=some w) : (test f i).2≤250*(w+1)^3 := by
  let x := (frobenius f (i+1)).1
  let y := SparseBitPolynomial.add x SparseBitSeed.Xword
  have hx : x.length≤w := by dsimp only [x]; rw [frobenius_value]; exact BitSparsePrimitives.frobenius_width hd _
  have hy : y.length≤w+2 := by
    dsimp only [y]
    rw [SparseBitPolynomial.length_add]
    exact max_le (by omega) (by change 2≤w+2; omega)
  have fr := (frobenius_slots f w (i+1) hf hd).trans
    (Nat.mul_le_mul_right (100*(w+1)^2) (by omega : i+1+1≤w+1))
  have g := (gcd_slots f.length (w+2) f y (by omega) hy).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hf) 1)
  have gWidth := SparseBitCharges.gcdLoop_width f.length (w+2) f y (by omega : f.length≤w+2) hy
  simp only [test,add_run,degree_run,Prod.fst,Prod.snd,gcd_value]
  change (frobenius f (i+1)).2+min x.length SparseBitSeed.Xword.length+(f.length+1)+
    (gcdLoop f.length f y).2+((SparseBitGcd.gcdLoop f.length f y).length+1)+1≤_
  have plus := Nat.min_le_left x.length SparseBitSeed.Xword.length
  nlinarith only [fr,g,gWidth,plus,hx,hf,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

def verify (f : Word) : List ℕ→Run Bool
  | [] => (true,1)
  | i::indices =>
    let one := test f i
    if one.1 then
      let out := verify f indices
      (out.1,one.2+out.2+1)
    else (false,one.2+1)

theorem verify_value (f : Word) (indices : List ℕ) : (verify f indices).1=
    indices.all (fun i=>decide (SparseBitGcd.natDegree (SparseBitGcd.gcd f
      (SparseBitPolynomial.add (SparseBitSeed.frobenius f (i+1)) SparseBitSeed.Xword))=0)) := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    by_cases h : (test f i).1=true
    · simpa only [verify,h,if_true,Prod.fst,List.all_cons,←test_value,Bool.true_and] using ih
    · have no : (test f i).1=false := Bool.eq_false_iff.mpr h
      simp only [verify,no,Bool.false_eq_true,if_false,Prod.fst,List.all_cons,←test_value,Bool.false_and]

theorem verify_slots (f : Word) (w : ℕ) (indices : List ℕ) (within : ∀i∈indices,i<w/2)
    (hf : f.length≤w+1) (hd : SparseBitGcd.degree? f=some w) :
    (verify f indices).2≤1+indices.length*(1+250*(w+1)^3) := by
  induction indices with
  | nil => simp [verify]
  | cons i tail ih =>
    have h := test_slots f w i (within i (List.mem_cons_self)) hf hd
    have t := ih (fun j mem=>within j (List.mem_cons_of_mem _ mem))
    unfold verify
    dsimp only
    rw [List.length_cons,Nat.succ_mul]
    split <;> omega

def check (f : Word) (w : ℕ) : Run Bool :=
  let out := verify f (List.range (w/2))
  (out.1,out.2+(w/2+1))

theorem check_value (f : Word) (w : ℕ) : (check f w).1=SparseBitSeed.check f w :=
  verify_value f (List.range (w/2))

theorem check_slots (f : Word) (w : ℕ) (hf : f.length≤w+1) (hd : SparseBitGcd.degree? f=some w) :
    (check f w).2+1≤600*(w+1)^4 := by
  have counted := verify_slots f w (List.range (w/2)) (fun i mem=>List.mem_range.mp mem) hf hd
  rw [List.length_range] at counted
  have scale := Nat.mul_le_mul_right (1+250*(w+1)^3) (by omega : w/2≤w)
  change (verify f (List.range (w/2))).2+(w/2+1)+1≤_
  nlinarith only [counted,scale,Nat.div_le_self w 2,Nat.zero_le w,Nat.zero_le (w*w),
    Nat.zero_le (w*w*w),Nat.zero_le (w*w*w*w)]

def search (w : ℕ) : List Word→Run (Option Word)
  | [] => (none,1)
  | f::fs =>
    let ok := check f w
    if ok.1 then (some f,ok.2+1) else
      let out := search w fs
      (out.1,ok.2+out.2+1)

theorem search_value (w : ℕ) (fs : List Word) : (search w fs).1=SparseBitSeed.search w fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : SparseBitSeed.check f w=true <;> simp [search,check_value,SparseBitSeed.search,h,ih]

theorem search_slots (w : ℕ) (fs : List Word) (within : ∀f∈fs,f∈SparseBitSeed.candidates w) :
    (search w fs).2≤1+fs.length*(600*(w+1)^4) := by
  induction fs with
  | nil => simp [search]
  | cons f fs ih =>
    have mem := within f (List.mem_cons_self)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have len := SparseBitSeed.lowWords_width hx
    have a := check_slots (x++[1]) w (by simp [len]) (by rw [BitSparsePrimitives.monic_degree,len])
    have b := ih (fun q h=>within q (List.mem_cons_of_mem _ h))
    unfold search
    dsimp only
    rw [List.length_cons,Nat.succ_mul]
    split <;> omega

def append (a b : Word) : Run Word := (a++b,a.length+1)

def extend (bit : ZMod 2) : List Word→Run (List Word)
  | [] => ([],1)
  | x::xs =>
    let w := append x [bit]
    let more := extend bit xs
    (w.1::more.1,w.2+more.2+1)

theorem extend_value (b : ZMod 2) (words : List Word) : (extend b words).1=words.map (fun w=>w++[b]) := by
  induction words with
  | nil => rfl
  | cons x xs ih => simp only [extend,append,Prod.fst,List.map_cons,ih]

theorem extend_slots (b : ZMod 2) (words : List Word) (w : ℕ) (short : ∀a∈words,a.length≤w) :
    (extend b words).2≤1+words.length*(w+2) := by
  induction words with
  | nil => simp [extend]
  | cons x xs ih =>
    have hx := short x (List.mem_cons_self)
    have rest := ih (fun a mem=>short a (List.mem_cons_of_mem _ mem))
    simp only [extend,append,Prod.snd,List.length_cons,Nat.succ_mul]
    omega

def lowWords : ℕ→Run (List Word)
  | 0 => ([[]],2)
  | w+1 =>
    let u := lowWords w
    let left := extend 0 u.1
    let right := extend 1 u.1
    (left.1++right.1,u.2+left.2+right.2+(left.1.length+1))

theorem low_words_value (w : ℕ) : (lowWords w).1=SparseBitSeed.lowWords w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [lowWords,Prod.fst,extend_value,ih,SparseBitSeed.lowWords]

theorem low_words_slots (w : ℕ) : (lowWords w).2≤BitSparseCorePrice.lowWordSlots w := by
  induction w with
  | zero => exact le_rfl
  | succ w ih =>
    let xs := SparseBitSeed.lowWords w
    have short : ∀a∈xs,a.length≤w := fun _ h=>(SparseBitSeed.lowWords_width h).le
    have l := extend_slots 0 xs w short
    have r := extend_slots 1 xs w short
    have p : 1≤xs.length := by
      rw [show xs.length=2^w from SparseBitSeed.lowWords_length w]
      exact Nat.one_le_pow _ _ (by decide)
    simp only [lowWords,Prod.snd,low_words_value,extend_value,List.length_map,BitSparseCorePrice.lowWordSlots]
    change (lowWords w).2+(extend 0 xs).2+(extend 1 xs).2+(xs.length+1)≤_
    nlinarith only [ih,l,r,p,Nat.zero_le w,Nat.zero_le (xs.length*w)]

def seed (m : ℕ) : Run (Option Word) :=
  let w := SparseSolverField.width m
  let all := lowWords w
  let monic := extend 1 all.1
  let out := search w monic.1
  (out.1,all.2+monic.2+out.2)

theorem seed_value (m : ℕ) : (seed m).1=
    SparseBitSeed.search (SparseSolverField.width m) (SparseBitSeed.candidates (SparseSolverField.width m)) := by
  simp only [seed,Prod.fst,search_value,extend_value,low_words_value,SparseBitSeed.candidates]

theorem seed_slots (m : ℕ) (positive : 0<m) :
    (seed m).2≤128*m^2*(640*(SparseSolverField.width m+1)^4) := by
  let w := SparseSolverField.width m
  let count := (SparseBitSeed.candidates w).length
  have len : (SparseBitSeed.lowWords w).length=count := by
    change (SparseBitSeed.lowWords w).length=(SparseBitSeed.candidates w).length
    rw [SparseBitSeed.lowWords_length,SparseBitSeed.candidate_length]
  have short : ∀a∈SparseBitSeed.lowWords w,a.length≤w := fun _ h=>(SparseBitSeed.lowWords_width h).le
  have init := (low_words_slots w).trans (BitSparseCorePrice.low_word_slots w)
  rw [←SparseBitSeed.candidate_length] at init
  have ext := extend_slots 1 (SparseBitSeed.lowWords w) w short
  rw [len] at ext
  have trials := search_slots w (SparseBitSeed.candidates w) (fun _ h=>h)
  have cap : count≤128*m^2 := (SparseBitCharges.candidate_slots m positive).le
  have countPos : 1≤count := by dsimp only [count]; rw [SparseBitSeed.candidate_length]; exact Nat.one_le_pow _ _ (by decide)
  simp only [seed,Prod.snd,low_words_value,extend_value]
  change (lowWords w).2+(extend 1 (SparseBitSeed.lowWords w)).2+(search w (SparseBitSeed.candidates w)).2≤_
  have each : 8*(w+1)+(w+2)+600*(w+1)^4+2≤640*(w+1)^4 := by
    have wle : w+1≤(w+1)^4 := Nat.le_self_pow (by decide : 4≠0) (w+1)
    omega
  calc
    _ ≤ count*(8*(w+1))+(1+count*(w+2))+(1+count*(600*(w+1)^4)) := Nat.add_le_add (Nat.add_le_add init ext) trials
    _ ≤ count*(8*(w+1))+(count+count*(w+2))+(count+count*(600*(w+1)^4)) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right countPos _) _) (Nat.add_le_add_right countPos _)
    _ = count*(8*(w+1)+(w+2)+600*(w+1)^4+2) := by ring
    _ ≤ _ := Nat.mul_le_mul cap each

end BitSparseSeedClock
set_option linter.hashCommand false in
#print axioms BitSparseSeedClock.seed_value
set_option linter.hashCommand false in
#print axioms BitSparseSeedClock.seed_slots
