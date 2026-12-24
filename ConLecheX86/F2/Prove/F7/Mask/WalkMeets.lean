import ConLecheX86.F2.Prove.F7.Mask.WalkEntry
import ConLecheX86.F2.Prove.F7.Mask.WalkApp
import ConLecheX86.F2.Prove.F7.Mask.WalkLam
import ConLecheX86.F2.Prove.F7.Mask.WalkProj
import ConLecheX86.F2.Prove.F7.Mask.WalkProjN
import ConLecheX86.F2.Prove.F7.Mask.WalkKnown
import ConLecheX86.F2.Prove.F7.Mask.WalkPeel
import ConLecheX86.F2.Prove.F7.Mask.WalkConst
import ConLecheX86.F2.Prove.F7.Mask.WalkStuck
import ConLecheX86.F2.Prove.F7.Mask.WalkAsk
import ConLecheX86.F2.Prove.F7.Mask.WalkQl
import ConLecheX86.F2.Prove.F7.Mask.WalkQin

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np : Nat) {npw nmp : Nat}
  (hnp : npw ≤ np) (hpw : (propPwC W npw).Meets 0 (Kraken.Labels.label! "prop_pw"))
  (hnm : nmp ≤ np) (hmp : (mkProjK (KView.withEnv W) nmp).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
  (hKv : Pj.KvLaw W) (hKt : Pj.T2Law W)

include hk hnp hpw hnm hmp hKv hKt

/-- **One level**: a walk with `lv` more heads below it, from the walks with fewer. -/
theorem walk_step (lv : Nat) (hrec : ∀ l, l < lv → (walkC (KView.withEnv W) walkM np l).Meets 0 (Kraken.Labels.label! "proj_mask_walk")) :
    (walkC (KView.withEnv W) walkM np lv).Meets 0 (Kraken.Labels.label! "proj_mask_walk") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed⟩ := hargs
  obtain ⟨hka, ⟨hrd, hwr⟩, harea⟩ := hacc
  refine (cuts W np lv x R ra t).runs_label (fun
    | .entry => r_entry W hk np lv x R ra t
    | .opens g i => r_opens W hk np lv x R ra t hregs g i
    | .standsl g n u E => r_standsl W hk np lv x R ra t g n u E
    | .standsh g h => r_standsh W hk np lv x R ra t g h (hnp := hnp) (hpw := hpw)
    | .disp g w h E L p => r_disp W hk np lv x R ra t g w h E L p
    | .app g w h E L p f a => r_app W hk np lv x R ra t g w h E L p f a
    | .appany g w f a E L p j => r_appany W hk np lv x R ra t g w f a E L p j
    | .appput g w f E L p v => r_appput W hk np lv x R ra t g w f E L p v
    | .bvar g w h E L p i => r_bvar W hk np lv x R ra t g w h E L p i
    | .lam g w h E L p ty b => r_lam W hk np lv x R ra t g w h E L p ty b
    | .lamenv g w h E L p ty b j => r_lamenv W hk np lv x R ra t g w h E L p ty b j
    | .laml g w h E L p => r_laml W hk np lv x R ra t g w h E L p
    | .lamend g w h E L p => r_lamend W hk np lv x R ra t g w h E L p
    | .proj g w h E L p sn i e => Pj.r_proj (W := W) (np := np) (lv := lv) hk x R ra t g w h E L p sn i e
    | .projn g w h L p sn i e f => r_projn W hk np lv x R ra t g w h L p sn i e f (hnm := hnm) (hmp := hmp)
    | .ask g w u L p => Pj.r_ask (W := W) (np := np) (lv := lv) hk hKt x R ra t g w u L p
    | .closed g w r L p => Pj.r_closed (W := W) (np := np) (lv := lv) hk x R ra t g w r L p
    | .const g w h L p c us => r_const W hk np lv x R ra t g w h L p c us
    | .any g w h L p c us j => r_any W hk np lv x R ra t g w h L p c us j
    | .constn g w h L p c us => r_constn W hk np lv x R ra t g w h L p c us (hnp := hnp) (hpw := hpw)
    | .known g w h L c us ci => r_known W hk np lv x R ra t g w h L c us ci
    | .peel g w h L c us v m u => Pf.r_peel W hk np lv x R ra t hnm hmp g w h L c us v m u
    | .value g w h L c us => Pj.r_value (W := W) (np := np) (lv := lv) hk hKv x R ra t g w h L c us
    | .other g w h E L p => r_other W hk np lv x R ra t g w h E L p
    | .othere g w h E L p j => r_othere W hk np lv x R ra t g w h E L p j
    | .othera g w h E L p => r_othera W hk np lv x R ra t g w h E L p
    | .otherl g w h E L p j => r_otherl W hk np lv x R ra t g w h E L p j
    | .othert g w h E L p => r_othert W hk np lv x R ra t g w h E L p
    | .stuck g w h L p => r_stuck W hk np lv x R ra t g w h L p
    | .stuckl g w h L p j => r_stuckl W hk np lv x R ra t g w h L p j hnp hpw
    | .q g w L p => r_q W hk np lv x R ra t g w L p
    | .qlast g w L p => r_qlast W hk np lv x R ra t g w L p
    | .ql g w Q fwd i => r_ql W hk np lv x R ra t g w Q fwd i
    | .qin g w h E Q fwd i top => r_qin W hk np lv x R ra t hrec g w h E Q fwd i top
    | .no g w => r_no W hk np lv x R ra t g w
    | .yes g w => r_yes W hk np lv x R ra t g w
    | .ret g b w => r_ret W hk np lv x R ra t g b w
    | .wait g w => r_wait W hk np lv x R ra t g w
    | .proof g w L p => r_proof W hk np lv x R ra t g w L p) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, h14, h15, hregs, rfl, hrep, hφ, hlim, hneed, hka, hrd, hwr, harea⟩ ?_
  simp only [walkC, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact hmem

/-- **`proj_mask_walk` meets its contract at every level**, from the contracts of `prop_pw` and `st_mk_proj` and two
laws of the kept words: the values of the constants (`Pj.KvLaw`), the projections' reductions (`Pj.T2Law`). -/
theorem walk_meets (lv : Nat) : (walkC (KView.withEnv W) walkM np lv).Meets 0 (Kraken.Labels.label! "proj_mask_walk") := by
  induction lv using Nat.strongRecOn with
  | ind lv ih => exact walk_step W hk np hnp hpw hnm hmp hKv hKt lv ih

end ConLecheX86.F2.Prove.F7.Mask
