import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M4a.BasisExt
import ConLecheX86.F2.Prove.F9.ArmsWholeFacts
import ConLecheX86.F2.Prove.F9.ArmsWholeRead
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F9.ArmsWholeFactsM
import ConLecheX86.F2.Prove.F9.ArmsWholeReadM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt)
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F9.Arms.Whole (KW recLiveOf_whole growsW_refl growsW_trans liveW_grows decW_grows lvlW_grows nameW_grows nsW_grows lpsLW_of lps_len_L)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Prove.F9.Arms.WholeM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

variable [XHost]

/-- **THE ARMS' VIEW at the whole view, over the map `M`**. -/
noncomputable def armsWhole (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) : ArmsIR where
  C := CW L2
  K := KW L2
  indArm := Arms.indArmHRF2 (CW L2) (KW L2)
  front := frontHF2 (CW L2) rd room cap preB Prep.prepH knotInitF2
  G := DG O
  V := F2.Prove.F9.IfaceWholeM.VW O M
  top := topW O
  VR := F2.Prove.F9.IfaceWholeM.VRW O M
  v_top _ _ _ _ := rfl
  Acc := ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap
  LoOK := LoOKW O
  LiveH := LiveW
  Grows := GrowsW O
  grows_refl := growsW_refl O O.grows_refl
  grows_trans h1 h2 := growsW_trans O O.grows_trans h1 h2
  live_grows hg hl := liveW_grows O hg hl
  lo_grows := lo_growsW O
  live_lt := fun h => h.2
  fv σ _ := fvW σ
  hlb st h := (looseBVarInS st (2 ^ 32 - 1) h 0).getD true
  harea := ConLecheX86.F2.Prove.F9.Arms.WholeReadM.harea_W O M
  hdr := ConLecheX86.F2.Prove.F9.Arms.WholeReadM.hdr_W O M
  nflag := ConLecheX86.F2.Prove.F9.Arms.WholeReadM.nflag_W O M
  LpsL _S _B d L lps := (∃ l, L = d.bb + BitVec.ofNat 64 (8 * l) ∧ LpsAt d.bw d.top l lps) ∧
    d.bw.length ≤ 2 ^ 32 ∧ d.top ≤ d.bw.length ∧ d.bb.toNat + 8 * d.bw.length < 2 ^ 64
  lps_cnt S B d σ g L' lps R h := lps_cnt_W O M S B d σ g L' lps R (lpsLW_of h)
  lps_rd S B d L' lps h := lps_rd_W M S B d L' lps (lpsLW_of h)
  lps_len S B d L' lps h := lps_len_L S B d L' lps h.1
  lps_at := fun _ _ _ l _ hsh h => ⟨⟨l, rfl, h⟩, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1⟩
  CurOK := ConLecheX86.F2.Prove.F9.IfaceWhole.CurW O
  cur_lt h := h.1
  cur_grows h hg he := ConLecheX86.F2.Prove.F9.IfaceWhole.CurW.grows O h hg he
  RL := ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW O
  rl_dec h := h.1
  rl_rec h := recLiveOf_whole h.2.1
  rl_kind σ _ σ' _ r hl hg := (L.live_kind σ σ' r (ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW.rec O hl) hg.1).withStretch O (ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW.grows O hg hl.2.2.2)
  basis_stable σ _ σ' _ r hl hg hk hb := L.basis_stable σ σ' r (ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW.rec O hl) hg.1 hk hb
  Inv := F2.Prove.F9.IfaceWholeM.InvW O M
  inv_of := F2.Prove.F9.IfaceWholeM.inv_ofW O M
  dec_grows hg hd := decW_grows O hg hd
  lvl_grows hg hd := lvlW_grows O hg hd
  name_grows hg hn := nameW_grows O hg hn
  decD_grows hg hd := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    exact Option.isSome_iff_exists.mpr ⟨d, ConLecheX86.Link.Kept.decD_ext hg.1 hd⟩
  ns_grows hg hd := nsW_grows O hg hd
  lp_grows hI hI' hg hn hd hy := ConLecheX86.F2.Prove.F9.Arms.Whole.lpW_grows hg.1 hI.1.1.wf hI'.1.1.wf hn hd hy
  own_grows _ _ _ _ _ hl ho hg := ho.grows hl.1 hg.1
  own_lp hI hl ho hv := ConLecheX86.F2.Prove.F9.Arms.Whole.ownW_lp hI.1.1.wf hl.1 ho hv

/-- Its view is the boundary view (by `rfl`), at every map. -/
theorem armsWhole_atDecl (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) : AtDeclR (armsWhole M O L) := fun _ _ => rfl

/-- **`toIface` of `armsWhole M` IS `IfaceWholeM.ifaceWhole M`** (by `rfl`): the arms' theorems at
`armsWhole M O L` are about `kindC (IfaceWholeM.ifaceWhole M O L) (some tag)`. -/
theorem armsWhole_toIface (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) :
    (armsWhole M O L).toIface = F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L := rfl

end ConLecheX86.F2.Prove.F9.Arms.WholeM
