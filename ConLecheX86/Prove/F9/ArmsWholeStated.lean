import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.M4a.BasisExt
import ConLecheX86.Prove.F9.ArmsWholeFacts
import ConLecheX86.Prove.F9.ArmsWholeRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt)
open ConLecheX86.Prove.F9.IfaceWhole

namespace ConLecheX86.Prove.F9.Arms.Whole

theorem recLiveOf_whole {σ : St} : ∀ {r : DeclH}, RecHandlesW σ r → RecLiveOf (C := CW) LiveW σ r
  | .defnDecl .., h => h
  | .thmDecl .., h => h
  | .opaqueDecl .., h => h
  | .axiomDecl .., h => h
  | .quotDecl .., h => h
  | .indDecl .., h => h

variable [XHost]

/-- **THE ARMS' VIEW at the whole view**. -/
def armsWhole (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLaws rd room cap preB) : ArmsI where
  C := CW
  K := KW
  indArm := indArmH CW KW
  front := frontH CW rd room cap preB Prep.prepH knotInit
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
  RL := RecLiveW
  rl_dec h := h.1
  rl_rec h := recLiveOf_whole h.2
  rl_kind σ _ σ' _ r hl hg := L.live_kind σ σ' r hl hg.1
  basis_stable σ _ σ' _ r hl hg hk hb := L.basis_stable σ σ' r hl hg.1 hk hb
  Inv := InvW O
  inv_of := inv_ofW O
  dec_grows hg hd := decW_grows O hg hd
  lvl_grows hg hd := lvlW_grows O hg hd
  name_grows hg hn := nameW_grows O hg hn
  decD_grows hg hd := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    exact Option.isSome_iff_exists.mpr ⟨d, ConLecheX86.Link.Kept.decD_ext hg.1 hd⟩
  ns_grows hg hd := nsW_grows O hg hd

/-- Its model IS the checker `theCheckerM3R` (by `rfl`). -/
theorem armsWhole_P (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLaws rd room cap preB) : (armsWhole O L).P = theCheckerM3R rd room cap preB := rfl

/-- Its view is the boundary view (by `rfl`). -/
theorem armsWhole_atDecl (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLaws rd room cap preB) : AtDecl (armsWhole O L) := fun _ _ => rfl

/-- **THE READ-ONLY TIER at the whole view**: the declaration level's tier of `armsWhole`
(`W := DeclCells S d ∗ V`, `Acc := Acc ∧ DeclAcc`). -/
def ccvWhole (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLaws rd room cap preB) : CcvI :=
  (armsWhole O L).toCcv (fvLift_of_atDecl _ (armsWhole_atDecl O L))

theorem toIface_data (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLaws rd room cap preB) :
    (armsWhole O L).toIface.P = (ifaceWhole O L).P ∧ (armsWhole O L).toIface.G = (ifaceWhole O L).G :=
  ⟨rfl, rfl⟩

theorem armsWhole_toIface (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLaws rd room cap preB) : (armsWhole O L).toIface = ifaceWhole O L := rfl

end ConLecheX86.Prove.F9.Arms.Whole
