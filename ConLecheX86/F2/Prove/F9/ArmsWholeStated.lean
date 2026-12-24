import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M4a.BasisExt
import ConLecheX86.F2.Prove.F9.ArmsWholeFacts
import ConLecheX86.F2.Prove.F9.ArmsWholeRead
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.F2.Prove.F9.RetopLink
import ConLecheX86.Hand.F2.Prove.F9.RetopLinkR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt)
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW)

namespace ConLecheX86.F2.Prove.F9.Arms.Whole
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

theorem recLiveOf_whole {L2 : Lim2} {σ : St L2} : ∀ {r : DeclH}, RecHandlesW σ r → RecLiveOf (C := CW L2) LiveW σ r
  | .defnDecl .., h => h
  | .thmDecl .., h => h
  | .opaqueDecl .., h => h
  | .axiomDecl .., h => h
  | .quotDecl .., h => h
  | .indDecl .., h => h

variable [XHost]

noncomputable def armsWhole {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) : ArmsIR where
  C := CW L2
  K := KW L2
  indArm := Arms.indArmHRF2 (CW L2) (KW L2)
  front := frontHF2 (CW L2) rd room cap preB Prep.prepH knotInitF2
  G := DG O
  V := VW O
  top := topW O
  VR := VRW O
  v_top _ _ _ _ := rfl
  Acc := AccW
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
  harea := WholeRead.harea_W O
  hdr := WholeRead.hdr_W O
  nflag := WholeRead.nflag_W O
  LpsL _S _B d L lps := (∃ l, L = d.bb + BitVec.ofNat 64 (8 * l) ∧ LpsAt d.bw d.top l lps) ∧
    d.bw.length ≤ 2 ^ 32 ∧ d.top ≤ d.bw.length ∧ d.bb.toNat + 8 * d.bw.length < 2 ^ 64
  lps_cnt S B d σ g L' lps R h := lps_cnt_W O S B d σ g L' lps R (lpsLW_of h)
  lps_rd S B d L' lps h := lps_rd_W S B d L' lps (lpsLW_of h)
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
  Inv := InvW O
  inv_of := inv_ofW O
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

end ConLecheX86.F2.Prove.F9.Arms.Whole
