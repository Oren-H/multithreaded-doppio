import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Bridge.MkNatLitKM
import ConLecheX86.F2.Compose.Bridge.LitKnotM
import ConLecheX86.F2.Compose.F7Edges.F7Edges07Lit
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.LitOkText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.PartReduceNatOutM

open ConLecheX86.F2.Compose (Views)

variable [XHost]

def ReduceNatOutM (M : LMap) (V : Views) : Prop :=
  ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) ∧
    ∃ nd : Nat, nd ≤ 65536 ∧
      (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "lit_ok") ∧
      (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "nat_succ") ∧
      (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "nat_binop") ∧
      (ConLecheX86.F2.Prove.F7.mkNatLitK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "st_mk_natlit")

theorem litNatK_of_litOkKM
    (hRun : ∀ {s : RState} {fe : EnvV} {hs : List (BitVec 32)}, s.store.WF →
      ConLecheX86.Prove.View.HOKW fe s.store hs →
      (Red.natLitHF2 fe).run s = .ok (natLitH s.store fe fe.wk, s))
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat}
    (h : (ConLecheX86.F2.Prove.F7.litOkK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "lit_ok")) :
    (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "lit_ok") :=
  ConLecheX86.F2.Compose.F7Edges07.litNatK_of_litOkK hRun (fun _ _ _ hrep => by
    obtain ⟨h1, -, -, h4, -⟩ := hrep
    exact ⟨h4, h1.wf⟩) h

theorem reduceNatCallees_ofM (M : LMap) {L0 : Nat} (hM : M.Is L0) {V : Views}
    (succK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.succC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    (binopK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.binopC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    (f_nat_succ : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_succ k →
      ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ"))
    (f_nat_binop : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_binop k →
      ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop"))
    (f_st_mk_natlit : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit k →
      ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    {ks kb km : Nat}
    (hs : XInfixAt ConLecheX86.Text.F2.fn.nat_succ ks)
    (hb : XInfixAt ConLecheX86.Text.F2.fn.nat_binop kb)
    (hm : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit km)
    {nd : Nat} (hnd : 136 ≤ nd) (hnd' : nd ≤ 65536)
    (hlit : (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      nd).Meets 0 (Kraken.Labels.label! "lit_ok")) :
    ∃ nd : Nat, nd ≤ 65536 ∧
      (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "lit_ok") ∧
      (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "nat_succ") ∧
      (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "nat_binop") ∧
      (ConLecheX86.F2.Prove.F7.mkNatLitK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
        (Kraken.Labels.label! "st_mk_natlit") :=
  ⟨nd, hnd', hlit,
    succK_whole M hM V.WL (by omega) (f_nat_succ hs (nd - 32) (by omega)),
    binopK_whole M hM V.WL (by omega) (f_nat_binop hb (nd - 136) (by omega)),
    ConLecheX86.F2.Compose.Bridge.MkNatLitKM.mkNatLitK_of_mkNatLitCM M V.WL _ rfl
      (fun _ _ _ h => h.2.2.2.2.2.lit.2) (f_st_mk_natlit hm) nd⟩

theorem reduceNatOut_of_fieldsM (M : LMap) {L0 : Nat} (hM : M.Is L0) {code ro : Program} {V : Views}
    (nat_succ : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_succ k → ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ"))
    (nat_binop : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_binop k → ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop"))
    (st_mk_natlit : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit k →
      ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (succK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.succC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    (binopK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.binopC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    [ConLecheX86.Compose.HostOf code ro]
    {ks kb km : Nat}
    (hs : XInfixAt ConLecheX86.Text.F2.fn.nat_succ ks)
    (hb : XInfixAt ConLecheX86.Text.F2.fn.nat_binop kb)
    (hm : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit km)
    (hlit : (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      65536).Meets 0 (Kraken.Labels.label! "lit_ok")) :
    ReduceNatOutM M V :=
  ⟨ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM.rnView_of_whole M V.WL,
    reduceNatCallees_ofM M hM (V := V) succK_whole binopK_whole
      nat_succ nat_binop st_mk_natlit hs hb hm (by omega) (by omega) hlit⟩

theorem reduceNatOut_of_closedM (M : LMap) {L0 : Nat} (hM : M.Is L0) {code ro : Program} {V : Views}
    (nat_succ : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_succ k → ∀ dg : Nat, dg + 32 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.succC.Meets (dg + 32) (Kraken.Labels.label! "nat_succ"))
    (nat_binop : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.nat_binop k → ∀ dg : Nat, dg + 136 < 2 ^ 64 →
        ConLecheX86.F2.Prove.Nat.Node.binopC.Meets (dg + 136) (Kraken.Labels.label! "nat_binop"))
    (st_mk_natlit : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit k →
      ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (succK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.succC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    (binopK_whole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      {d nd : Nat}, d ≤ nd → ∀ {e : Int64}, ConLecheX86.F2.Prove.Nat.Node.binopC.Meets d e →
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e)
    (hRun : ∀ {s : RState} {fe : EnvV} {hs : List (BitVec 32)}, s.store.WF →
      ConLecheX86.Prove.View.HOKW fe s.store hs →
      (Red.natLitHF2 fe).run s = .ok (natLitH s.store fe fe.wk, s))
    [ConLecheX86.Compose.HostOf code ro]
    (hfind : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find"))
    {ks kb km kl : Nat}
    (hs : XInfixAt ConLecheX86.Text.F2.fn.nat_succ ks)
    (hb : XInfixAt ConLecheX86.Text.F2.fn.nat_binop kb)
    (hm : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_natlit km)
    (hkl : XInfixAt ConLecheX86.Text.Version26.fn.lit_ok kl) :
    ReduceNatOutM M V :=
  reduceNatOut_of_fieldsM M hM (code := code) (ro := ro) nat_succ nat_binop st_mk_natlit succK_whole binopK_whole
    hs hb hm
    (litNatK_of_litOkKM hRun M V.WL
      (ConLecheX86.F2.Compose.Bridge.LitKnotM.litOkK_of_litOkCM M V.WL
        (fun hwf hd => ConLecheX86.F2.Prove.F7.Slc.nameH_hit' hwf hd) (fun _ _ _ _ hk => hk.2.lit.1)
        (ConLecheX86.F2.Prove.F7.LitOk.lit_ok_meetsC hkl hfind) (by omega)))

end ConLecheX86.F2.Compose.PartReduceNatOutM
