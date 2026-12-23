import ConLecheX86.Prove.F11.Blk.DecDLive
import ConLecheX86.Prove.F11.Blk.ReadBlockC

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Blk.DecDLive

namespace ConLecheX86.Prove.F11.Blk.DecDRuleCtor

/-- `decRule` succeeds only where its constructor decodes as a name. -/
theorem decRule_ctor {st : Store} {r : RecRuleH} (h : (st.decRule r).isSome) : (st.decodeN r.ctor).isSome := by
  cases hn : st.decodeN r.ctor with
  | some _ => rfl
  | none =>
    exfalso
    unfold Store.decRule at h
    simp [hn] at h

/-- **Every rule of a recursor in a decoded IND record names a constructor that decodes** (`Leaf.LiveNm`). -/
theorem decD_ind_ruleCtor {st : Store} {b : List CInfoH} {nP : Nat} (h : (st.decD (.indDecl b nP)).isSome) :
    ∀ c ∈ b, ∀ v mI rP isK rs, c = .recInfo v mI rP isK rs → ∀ ru ∈ rs, Leaf.LiveNm st ru.ctor := by
  intro c hc v mI rP isK rs hceq ru hru
  subst hceq
  exact decRule_ctor (rbl_mapM_isSome_mem (rbl_decCI_rules (rbl_decD_ind_mem h _ hc)) ru hru)

end ConLecheX86.Prove.F11.Blk.DecDRuleCtor
