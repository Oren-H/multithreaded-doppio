import ConLecheX86.F2.Prove.UwL.Meets
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.Head.CoreR
import ConLecheX86.F2.Prove.Head.WmTie
import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.F2.Prove.F7.UnfoldCode2Text

open Kraken.X64

open ConLeche
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk)
open ConLecheX86.F2.Prove.UwL (Laws Callees appNK)
open ConLecheX86.F2.Prove.Head (wmF UWm wmCoreC Regions roomOK WMem)

namespace ConLecheX86.F2.Compose.Supply.UwlSupply

noncomputable section

/-- What a call of `unfold_whnf_c` in the knot at rank `n` fixes; `nu` bytes below `rsp`. -/
def envU (L2 : Lim2) (K : EnvV → Nat → Bool → KnotH) (n nu : Nat) : ConLecheX86.F2.Prove.UwL.Env :=
  ⟨L2, wmF, K, ConLecheX86.F2.Prove.F7.InstLr.lrH, n, nu⟩

/-- **The name's number is 8 or more exactly at the names with an operation's number.** -/
theorem coded_num {fe : EnvV} {st : Store} {us : List (BitVec 32)} (hF : NameFlagsOK st fe.wk us) {n : Handle} {v : NodeN} (hn : st.node? n = some (.n v)) :
    8 ≤ (us.getD (n + 5) 0#32).toNat % 32 ↔ codedH fe n = true := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hF n v hn
  have hw : ConLecheX86.Prove.F7.flagNumW (u64At us (n + 4)) = (us.getD (n + 5) 0#32).toNat % 32 := by
    have hu : (u64At us (n + 4)).toNat = (us.getD (n + 4) 0#32).toNat + (us.getD (n + 5) 0#32).toNat * 2 ^ 32 :=
      ConLecheX86.Prove.Store.toNat_u64AtU us (n + 4)
    have h4 := (us.getD (n + 4) 0#32).isLt
    unfold ConLecheX86.Prove.F7.flagNumW
    rw [hu]; omega
  rw [hw] at h1 h2 h3 h4
  have hc : codedH fe n = natOpNameH fe.wk n := by
    have h : codedNames = WkN.natOpNames ++ (WkN.natDivModNames ++ (WkN.byteOpNames ++ WkN.ofListGateNames)) := rfl
    unfold codedH natOpNameH natOpNamesH natDivModNamesH byteOpNamesH ofListGateNamesH nameIn
    rw [h, List.any_append, List.any_append, List.any_append, Bool.or_assoc, Bool.or_assoc]
    rfl
  rw [hc]
  simp only [natOpNameH, Bool.or_eq_true, h1, h2, h3, h4]
  omega

variable [XHost]

/-- **What the whole view and the machine's functions say.** -/
theorem laws_whole (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (n nu : Nat) : Laws (wholeKView M L) (envU L2 K n nu) where
  cv := ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M L
  num := fun hr _ _ hn => coded_num hr.2.2.1.flags hn
  ask := fun _ _ _ _ => rfl

/-- **`unfold_whnf_c` at the whole view**, `nu` bytes below `rsp` (4,096 at least). `nc`, `nd`, `nm`: what `wm_core`, `inst_rev_range_m` and `inst_rev_range_c`, `mk_app_n` use before
they read a guard. -/
theorem uwl_whole (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.unfold_def k) {n nu nc nd nm : Nat}
    (h1 : 4096 ≤ nu) (h2 : nu ≤ 65536) (hnc : nc + 8 ≤ 2952) (hnd : nd + 8 ≤ 2952) (hnm : nm + 8 ≤ 2952)
    (hfind : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hcval : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv (wholeKView M L))).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (hfill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (happn : (appNK (wholeKView M L) nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hrange : (instRevRangeK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hrangeC : (instRevRangeCK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hlr : (ConLecheX86.F2.Prove.F7.InstLr.instLrK (KView.withEnv (wholeKView M L))).Meets 0 (Kraken.Labels.label! "inst_lr"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hcore : (wmCoreC L2 (wholeKView M L) K wmF nc n n).Meets 0 (Kraken.Labels.label! "wm_core"))
    (hwc : (whnfCoreC (KView.withEnv (wholeKView M L)) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) :
    (Loop.uwlC (KView.withEnv (wholeKView M L)) K (UWm L2) n nu).Meets 0 (Kraken.Labels.label! "unfold_whnf_c") := by
  obtain ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F7.UnfoldCode.uwc_at hk
  exact ConLecheX86.F2.Prove.UwL.uwl_meets (E := envU L2 K n nu) hk' (laws_whole M L K n nu)
    ⟨hfind, hcval, hfill, happn, hrange, hrangeC, hlr, rfl, happ, storeT2_keep, hcore, hwc, hnc, hnd, hnm⟩ (wholeStk M L) h1 h2

end

end ConLecheX86.F2.Compose.Supply.UwlSupply
