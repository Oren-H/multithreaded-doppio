import ConLecheX86.F2.Prove.F11.Tbl.CheckTables151Defs
import ConLecheX86.Prove.F11.Tbl.CheckTablesTail81Sat
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux (allM_cons_true allM_nil hlb_run halves_getD tq_split lo_putW and_ne)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr (live_ent hdrD_of_ent bit8_toNat fld8_lt hi16_toNat fld16_lt hi16_eq_iff hi16_shr liveNm_ext)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151 (TQes tqes_of Frame W frame7 wpS_ent ro_rd frame_weak any_frame any_absorb)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
open ConLecheX86.Prove.F11.Tbl.CheckTablesTail81 (exitS_ent81 flag0_81 flag1_81 flag2_81 lo32_put81 u_eq81 sat81w_ge sat81w_inc sat81w_lt)

/-- One more body passed. -/
theorem body_step81 {I : IndCtx RState} {fe : EnvV} {t : ProjTableH} {σi σ σ' : RState} {j : Nat}
    (hj : j < t.bodies.size) (hbd : BodyDone I fe t σi j σ)
    (h : @CtModel.bodyCheck RState I fe t t.bodies[j] σ = .ok (true, σ')) :
    BodyDone I fe t σi (j + 1) σ' := by
  intro r σ'' hr
  apply hbd
  have hl : j < t.bodies.toList.length := by simpa using hj
  rw [List.drop_eq_getElem_cons hl, Array.getElem_toList, allM_cons_true h]
  exact hr

/-- **The range field as the text tests it** (M1 v2: `satLbr = 0xFFFF`): all ones is the saturated value; any other
value is the field `lbr` itself, below saturation. The one place the proof reads `satLbr`. -/
theorem rng_read81 {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = 65535 → st.lbr h = satLbr) ∧
    (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 ≠ 65535 →
      st.lbr h ≠ satLbr ∧ ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = st.lbr h) := by
  have e : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = st.lbr h := hdr_lbr hok hv
  have hs : satLbr = 65535 := rfl
  refine ⟨fun hf => ?_, fun hf => ⟨?_, e⟩⟩
  · rw [← e, hf, hs]
  · rw [← e, hs]; exact hf

variable [XHost] (T : TierI)

/-- **`ib_check_tables__fail`**: `jmp cl_exhausted`, the give-up, from any state whose `r14`, `r15`, `df` and
kept registers are the entry's and any memory that holds the caller's frame `R`. -/
theorem at_fail {k : Nat} (hk : XInfixAt code k) (nd : Nat) (es : List (Option ProjTableH))
    (hdr : List (BitVec 64)) (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat)
    (u : MachineData) (M : DataMem → Prop)
    (h14 : u.regs.r14 = t.regs.r14) (h15 : u.regs.r15 = t.regs.r15) (hdf : u.df = false) (hkept : Kept t u)
    (hM : ∀ m, M m → m ⊨ anyHeap ∗ R) :
    ExitS (fun a' s' => Runs a' s' ((cuts T nd es hdr a R ra t).Tgt ((checkTablesC T nd).Outcome 0 a R ra t) n))
      (Kraken.Labels.label! "ib_check_tables__fail") u M := by
  xrun hk
  all_goals first
    | exact exit_end fun m hm => ConLecheX86.F2.Prove.F11.ibC.out_end T Exit.GiveUp.exhausted h14 h15 hdf hkept (hM m hm)
    | (xend; exact ConLecheX86.F2.Prove.F11.ibC.out_end T Exit.GiveUp.exhausted h14 h15 hdf hkept (hM _ ‹_›))

end ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
