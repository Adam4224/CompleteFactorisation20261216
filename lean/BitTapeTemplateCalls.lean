module

public import BitTapeTemplateLayout

@[expose] public section

/-! Fill the Site and validation template tapes at their caller-visible
ports while restoring every unary dimension and index input. -/
namespace BitTape.Template

def makeRows := rowLink.call (Fanout.rule .mark true false false) .start .done (Fanout.stopped _ _ _ _)
def makeCols := colLink.call (Fanout.rule .mark false false false) .start .done (Fanout.stopped _ _ _ _)
def makeKeys := keyLink.call (Fanout.rule (.bit false) false true false) .start .done (Fanout.stopped _ _ _ _)
def makeCoeffs := coeffLink.call (Fanout.rule (.bit false) false true true) .start .done (Fanout.stopped _ _ _ _)
def copyIndex := Block.copy (I:=Stack) (.inr .index) (.inr .indexWork) (by decide)
def finish := prepLink.call Validate.Prep.rule Validate.Prep.start Validate.Prep.done Validate.Prep.stopped

theorem rows_exec (v : Layout) (m : ℕ) (tally : v.m = List.replicate m .mark)
    (empty : v.site.fwZero = []) (noCount : v.site.count = []) :
    makeRows.Exec (bank v)
      (bank {v with site := {v.site with fwZero := List.replicate m .mark,count := Sample.counter (2*m)}})
      (3*m+3) := by
  have h := Fanout.runs .mark true false false (List.replicate m Cell.mark)
  simp only [Fanout.copies,Fanout.price,ite_true,Bool.false_eq_true,ite_false,List.length_replicate] at h
  apply rowLink.invoke (Fanout.stopped _ _ _ _) h
  · intro i; cases i <;> simp [Link.get,rowLink,Fanout.store,bank,Site.bank,tally,empty,noCount]
  · intro i; cases i <;> simp [Link.get,rowLink,Fanout.store,bank,Site.bank,tally,Sample.counter]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem cols_exec (v : Layout) (n : ℕ) (tally : v.n = List.replicate n .mark)
    (empty : v.site.bwZero = []) (noCount : v.bitZero = []) :
    makeCols.Exec (bank v)
      (bank {v with site := {v.site with bwZero := List.replicate n .mark},bitZero := List.replicate n .mark})
      (2*n+3) := by
  have h := Fanout.runs .mark false false false (List.replicate n Cell.mark)
  simp only [Fanout.price,Fanout.copies,Bool.false_eq_true,ite_false,List.length_replicate,one_mul] at h
  apply colLink.invoke (Fanout.stopped _ _ _ _) h
  · intro i; cases i <;> simp [Link.get,colLink,Fanout.store,bank,Site.bank,tally,empty,noCount]
  · intro i; cases i <;> simp [Link.get,colLink,Fanout.store,bank,Site.bank,tally]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem keys_exec (v : Layout) (w : ℕ) (tally : v.w = List.replicate w .mark)
    (a : v.site.a = []) (c : v.site.c = []) (key : v.packetKey = []) :
    makeKeys.Exec (bank v)
      (bank {v with
        site := {v.site with a := bits (List.replicate w false),c := bits (List.replicate w false)}
        packetKey := bits (List.replicate w false)}) (2*w+3) := by
  have h := Fanout.runs (.bit false) false true false (List.replicate w Cell.mark)
  simp only [Fanout.price,Fanout.copies,Bool.false_eq_true,ite_false,ite_true,List.length_replicate,one_mul,List.append_nil] at h
  apply keyLink.invoke (Fanout.stopped _ _ _ _) h
  · intro i; cases i <;> simp [Link.get,keyLink,Fanout.store,bank,Site.bank,tally,a,c,key]
  · intro i; cases i <;> simp [Link.get,keyLink,Fanout.store,bank,Site.bank,tally,bits]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem coeffs_exec (v : Layout) (k : ℕ) (tally : v.k = List.replicate k .mark)
    (b : v.site.b = []) (mid : v.site.middle = []) (zero : v.site.zero = []) :
    makeCoeffs.Exec (bank v)
      (bank {v with site := {v.site with
        b := bits (List.replicate k false)
        middle := bits (List.replicate k false)
        zero := Dot.blank k}}) (2*k+3) := by
  have h := Fanout.runs (.bit false) false true true (List.replicate k Cell.mark)
  simp only [Fanout.price,Fanout.copies,Bool.false_eq_true,ite_false,ite_true,List.length_replicate,one_mul] at h
  apply coeffLink.invoke (Fanout.stopped _ _ _ _) h
  · intro i; cases i <;> simp [Link.get,coeffLink,Fanout.store,bank,Site.bank,tally,b,mid,zero]
  · intro i; cases i <;> simp [Link.get,coeffLink,Fanout.store,bank,Site.bank,tally,bits,Dot.blank,ScaleRun.maskRow]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem index_exec (v : Layout) (w i : ℕ) (index : v.index = bits (low i w)) (empty : v.indexWork = []) :
    copyIndex.Exec (bank v) (bank {v with indexWork := bits (low i w)}) (3*w+4) := by
  have h := Block.copy_exec (i:=Sum.inr Extra.index) (j:=Sum.inr Extra.indexWork)
    (m:=bank v) (s:=bank {v with indexWork := bits (low i w)}) (by decide) index empty rfl
    (by rintro (j|j) neq <;> cases j <;> first | rfl | exact False.elim (neq rfl))
  simpa [copyIndex,bits,low] using h

theorem prep_exec (v : Layout) (w n i : ℕ) (count : v.bitZero = List.replicate n .mark)
    (index : v.indexWork = bits (low i w)) (empty : v.query = []) :
    finish.Exec (bank v)
      (bank {v with bitZero := Pass.zeroRows w 1 n,query := Merge.support w [(i,0)],indexWork := []})
      (Validate.Prep.price w n) := by
  apply prepLink.invoke Validate.Prep.stopped (Validate.Prep.runs w n i)
  · rintro (_|j)
    · exact count.symm
    · cases j <;> simp [Link.get,prepLink,Validate.Prep.initial,Validate.Prep.bank,Validate.Query.store,bank,index,empty]
  · rintro (_|j)
    · rfl
    · cases j <;> rfl
  · rintro (j|j) h <;> cases j <;> first | rfl | cases h

end BitTape.Template
