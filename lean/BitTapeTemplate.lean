module

public import BitTapeTemplateCalls

@[expose] public section

/-! Build all Site and validation templates from the original dimension
tallies. The only encoded numeric input is the distinguished row key. -/
namespace BitTape.Template

def block : Block Stack := makeRows.seq (makeCols.seq (makeKeys.seq (makeCoeffs.seq (copyIndex.seq finish))))

def price (m n w k : ℕ) := 3*m+2*n+5*w+2*k+21+Validate.Prep.price w n

theorem price_le (m n w k : ℕ) : price m n w k ≤ 30*(m+n+1)*(w+k+3) := by
  unfold price Validate.Prep.price Zero.price
  ring_nf
  omega

theorem exec (v : Site.Layout) (m n w k i : ℕ) :
    block.Exec (initial v m n w k i) (prepared v m n w k i) (price m n w k) := by
  let v₀ := tallies (clearTemplates v) m n w k i
  let v₁ : Layout := {v₀ with site := {v₀.site with fwZero := List.replicate m .mark,count := Sample.counter (2*m)}}
  let v₂ : Layout := {v₁ with site := {v₁.site with bwZero := List.replicate n .mark},bitZero := List.replicate n .mark}
  let v₃ : Layout := {v₂ with
    site := {v₂.site with a := bits (List.replicate w false),c := bits (List.replicate w false)}
    packetKey := bits (List.replicate w false)}
  let v₄ : Layout := {v₃ with site := {v₃.site with
    b := bits (List.replicate k false)
    middle := bits (List.replicate k false)
    zero := Dot.blank k}}
  let v₅ : Layout := {v₄ with indexWork := bits (low i w)}
  have rows := rows_exec v₀ m rfl rfl rfl
  have cols := cols_exec v₁ n rfl rfl rfl
  have keys := keys_exec v₂ w rfl rfl rfl rfl
  have coeff := coeffs_exec v₃ k rfl rfl rfl rfl
  have index := index_exec v₄ w i rfl rfl
  have query := prep_exec v₅ w n i rfl rfl rfl
  exact (rows.seq (cols.seq (keys.seq (coeff.seq (index.seq query))))).mono (by unfold price; omega)

theorem paid (v : Site.Layout) (m n w k i : ℕ) :
    block.Paid (initial v m n w k i) (prepared v m n w k i) (2*price m n w k) :=
  (exec v m n w k i).paid

end BitTape.Template
#print axioms BitTape.Template.exec
#print axioms BitTape.Template.paid
