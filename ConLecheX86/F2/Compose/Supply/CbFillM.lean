import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Compose.Bridge.OvlM
import ConLecheX86.F2.Compose.Bridge.PinLawsM
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.TablesBridgeKeep292
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTopF
import ConLecheX86.F2.Prove.F11.Tbl.BtProof
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.View
import ConLecheX86.F2.Prove.F11.Drv.PassRec
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CbFillM

theorem pins_of_hrTM [XHost] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {V : ConLecheX86.F2.Compose.Views}
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (hrT : ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN = ConLecheX86.F2.Compose.TierM.tierOfMR M V) :
    ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) := by
  have h : ConLecheX86.F2.Prove.F7.KView.withEnv W =
      ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) :=
    congrArg ConLecheX86.F2.Prove.F11.TierI.V hrT
  have hN' : ∀ S B x,
      NoRO (ConLecheX86.F2.Prove.F7.KCells
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) S B x) := by
    rw [← h]; exact hN
  have hp := ConLecheX86.F2.Compose.Bridge.PinLawsM.pinsLaw_wholeM M V.WL K I hI hN'
  unfold ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw at hp ⊢
  simp only [ConLecheX86.F2.Prove.F11.Drv.tierE] at hp ⊢
  rw [h]
  exact hp

theorem ovl_of_hrTM [XHost] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {V : ConLecheX86.F2.Compose.Views}
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (hrT : ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN = ConLecheX86.F2.Compose.TierM.tierOfMR M V) :
    ConLecheX86.F2.Compose.Bridge.OvlLaws V.L2 W := by
  have h : ConLecheX86.F2.Prove.F7.KView.withEnv W =
      ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) :=
    congrArg ConLecheX86.F2.Prove.F11.TierI.V hrT
  have h1 : ConLecheX86.F2.Compose.Bridge.OvlLaws V.L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) := by
    rw [h]; exact ConLecheX86.F2.Compose.Bridge.OvlM.ovlLaws_wholeM M V.WL
  refine ⟨fun hb hw hx => h1.hOK hb hw hx, fun hb hw hx => h1.keptOK hb hw hx, ?_⟩
  obtain ⟨KK⟩ := h1.kept
  exact ⟨{ xi := KK.xi, pi := KK.pi, hi := KK.hi, li := KK.li, t1m := KK.t1m, t2m := KK.t2m, rest := KK.rest,
           cells := KK.cells, lenW := KK.lenW, lenRest := KK.lenRest, lenCells := KK.lenCells, lenOK := KK.lenOK, krel := KK.krel, lrel := KK.lrel, lbound := KK.lbound, hbound := KK.hbound, live := KK.live,
           llive := KK.llive, acc := KK.acc, rbase := KK.rbase, back := KK.back,
           bump := KK.bump, bumpPop := KK.bumpPop }⟩

/-- `ib_check_block → ib_reduce_members` at the map's tier. -/
theorem edge_rmM [XHost] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {V : ConLecheX86.F2.Compose.Views}
    (f_ib_reduce_members : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
      (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
      ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (ConLecheX86.F2.Compose.TierM.tierOfMR M V) →
      (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_reduce_members"))
    (T : ConLecheX86.F2.Prove.F11.TierI) (nr : Nat) (hT : T = ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    {k_rm : Nat} (h_rm : XInfixAt ConLecheX86.Text.Version29.fn.ib_reduce_members k_rm)
    (na nc nw ns np nq : Nat) (hle : na ≤ nr ∧ nc ≤ nr ∧ nw ≤ nr ∧ nq ≤ nr ∧ ns ≤ nr ∧ np ≤ nr)
    (h48 : 80 ≤ nw) (h40 : 40 ≤ nq) (hcC : ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc)
    (hpins : ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw T) :
    (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC T nr).Meets 0 (Kraken.Labels.label! "ib_reduce_members") := by
  subst hT; exact f_ib_reduce_members h_rm nr na nc nw ns np nq hle h48 h40 hcC hpins

theorem cb_fillM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {code ro : Program}
    {V : ConLecheX86.F2.Compose.Views}
    (t_al : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (t_nn : ConLecheX86.Text.F2.fn.ib_name_nodup <:+: code)
    (t_rm : ConLecheX86.Text.Version29.fn.ib_reduce_members <:+: code)
    (t_ir : ConLecheX86.Text.F2.fn.ib_is_rec <:+: code)
    (t_pt : ConLecheX86.Text.Version29.fn.ovl_pop_to <:+: code)
    (t_tb : ConLecheX86.Text.F2.fn.ib_block_tables <:+: code)
    (f_ib_alloc : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (f_ib_name_nodup : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_name_nodup k →
      ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (f_ib_reduce_members : ∀ [XHost] [HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
      (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
      ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (ConLecheX86.F2.Compose.TierM.tierOfMR M V) →
      (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_reduce_members"))
    (f_ib_is_rec : ∀ [XHost] [HostOf code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
      ∀ {Lw : ConLecheX86.F2.Prove.View.WholeLaws V.L2},
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (f_ovl_pop_to : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.ovl_pop_to k →
      ConLecheX86.F2.Prove.Env.ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (h_fl : ∀ [XHost] [HostOf code ro] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState) (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        Iota.FlagsAt.Forms.faView ntb).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (h_spb : ∀ [XHost] [HostOf code ro] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState) (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
        (Kraken.Labels.label! "ib_struct_proj_bodies"))
    (h_ps : ∀ [XHost] [HostOf code ro] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState) (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I), ∀ np : Nat, 656 ≤ np →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG Iota.FlagsAt.Forms.faView) TailPL
        (ConLecheX86.F2.Prove.F11.Drv.PassPS Iota.FlagsAt.Forms.faView) np).Meets 0 (Kraken.Labels.label! "ib_check_block_pass"))
    (h_tl : ∀ [XHost] [HostOf code ro] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState) (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I), ∀ (BK : BlockRel),
      (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) → ∀ (nl : Nat),
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
      (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG Iota.FlagsAt.Forms.faView) TailPL TabsQV BK
        nl).Meets 0 (Kraken.Labels.label! "ib_check_block_tail")) :
    ∀ [XHost] [HostOf code ro] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_block k → ∀ (nd na nr np nt nl no : Nat),
      (na ≤ nd ∧ 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd ∧ 656 ≤ np) →
      (ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np ∧ ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nr ∧
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl) →
      ∀ (BK : BlockRel),
      (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) →
      ConLecheX86.F2.Prove.F11.Drv.BoolPinsLaw (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) →
      (∀ (st st' : Store) (R R1 : RO) (b : Blk) (block : List CInfoH) (pa rt : BitVec 64) (p : BlockShape)
        (hdr mw hdr' mw' : List (BitVec 64)) (v : List MemberShape),
        ConLecheX86.F2.Prove.F11.Drv.PassPS Iota.FlagsAt.Forms.faView st R b block pa p → InRO R pa hdr → InRO R (G2.shMembers hdr) mw →
        hdr.length = 9 → mw.length = 5 * p.k → (∀ a x y, InRO R a x → InRO R a y → x.length = y.length → x = y) →
        st.Ext st' →
        hdr'.length = 9 → hdr'.getD 6 0#64 = rt + 72#64 → (∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        mw'.length = 5 * p.k → (∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64) →
        (∀ i, i < p.k → lo32 mw' (5 * i) = lo32 mw (5 * i) ∧ (hi32 mw' (5 * i)).toNat = (v.getD i default).cvT.type) →
        v.length = p.members.length →
        (∀ i (h : i < p.members.length),
          v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) →
        (∀ ms ∈ v, LiveE st' ms.cvT.type) →
        ConLecheX86.F2.Prove.F11.Drv.PassPS Iota.FlagsAt.Forms.faView st'
          (R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) b block rt { p with members := v }) →
      (ConLecheX86.F2.Prove.F11.Drv.cbIC W K I hI hN TabsQV BK Iota.FlagsAt.Forms.faView
        (ConLecheX86.F2.Prove.F11.Drv.PassPS Iota.FlagsAt.Forms.faView) nd).Meets 0 (Kraken.Labels.label! "ib_check_block") := by
  intro _ _ W K I hI hN hW0 hK0 hIt0 k hk nd na nr np nt nl no hle hcc BK hBK hpins hPS
  have hrT : ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN = ConLecheX86.F2.Compose.TierM.tierOfMR M V := by
    subst hW0 hK0 hIt0; rfl
  have hW := ovl_of_hrTM W K I hI hN hrT
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_al
  obtain ⟨_, h_nn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_nn
  obtain ⟨_, h_rm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_rm
  obtain ⟨_, h_ir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_ir
  obtain ⟨_, h_pt⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_pt
  obtain ⟨_, h_tb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) t_tb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hle
  obtain ⟨c1, c2, c3⟩ := hcc
  have h80 : 80 ≤ nr := by
    have := c2
    simp only [ConLecheX86.F2.Prove.F9.Arms.ccvNeed, ConLecheX86.F2.Prove.F9.Arms.calleeNeed] at this
    lia
  exact ConLecheX86.F2.Prove.F11.Drv.CheckBlock.ib_check_block_meets_passRecGF
    W K I hI hN TabsQV BK Iota.FlagsAt.Forms.faView (ConLecheX86.F2.Prove.F11.Drv.PassPS Iota.FlagsAt.Forms.faView) nd
    Iota.FlagsAt.Forms.faView hk na nr np (48 + (64 + (nd - 112))) nl no
    ⟨h1, h2, h3, by lia, h5, h6, h7⟩ TailPL
    (fun _ _ _ hx h => ConLecheX86.Prove.F11.Drv.TailPL.ext hx h) hPS hpins
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) na
      (f_ib_alloc h_al))
    (f_ib_name_nodup h_nn)
    (edge_rmM f_ib_reduce_members (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) nr hrT h_rm nr nr nr nr nr nr
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      h80 (by lia) c2 (pins_of_hrTM W K I hI hN hrT))
    (f_ib_is_rec (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) h_ir (Lw := V.WL)
      ((congrArg (fun T : ConLecheX86.F2.Prove.F11.TierI => T.V) hrT).trans
        (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL)))
    (h_ps W K I hI hN hW0 hK0 hIt0 np h8 c1)
    (ConLecheX86.F2.Prove.F11.Drv.tablesKW_TabsQV_of_blockTablesKW (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
      Iota.FlagsAt.Forms.faView (64 + (nd - 112))
      (ConLecheX86.F2.Prove.F11.Tbl.BlockTables.ib_block_tables_meets_keep
        (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) h_tb Iota.FlagsAt.Forms.faView (nd - 112)
        (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
          (nd - 112) (f_ib_alloc h_al))
        (h_fl W K I hI hN hW0 hK0 hIt0 (nd - 112) (by lia))
        (h_spb W K I hI hN hW0 hK0 hIt0 (nd - 112) (by lia))))
    (h_tl W K I hI hN hW0 hK0 hIt0 BK hBK nl c3)
    (ConLecheX86.F2.Compose.Bridge.ovlPopToIC_of_ovlPopToC V.L2 W K I hI hN hW no (f_ovl_pop_to h_pt))

end ConLecheX86.F2.Compose.Supply.CbFillM

/-! Axiom print. -/
