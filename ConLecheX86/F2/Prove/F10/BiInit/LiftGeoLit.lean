import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F10.BiInit.LiftGeo
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenByteMakersVC
import ConLecheX86.F2.Prove.Store.GenMkByteLit2
import ConLecheX86.Compose.Bridge.B11Gen

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (rg ac_pre_ext ac_post_ext)

namespace ConLecheX86.F2.Prove.F10.BiInit.GeoLit

open ConLecheX86.F2.Prove.F10.BiInit (ends_of_maker bvarOK_of_internC2)
open ConLecheX86.F2.Prove.F10.BiInit.Geo (genPost_liftGGeo genPost_liftGeo mk_geo)

variable [XHost]

/-! ## The three makers at `wTg i0` -/

/-- **`st_intern_str` at `wTg i0`**, in the tables form `internStrVC` (the chunk model `internSC2`, the pad fact at
the placement). -/
theorem internStr_vcG (i0 : StoreTImg)
    (h : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (x : String) :
    (ConLecheX86.F2.Prove.Store.internStrVC (ConLecheX86.F2.Compose.Bridge.wTg i0) x).Meets 0
      (Kraken.Labels.label! "st_intern_str") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hl⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, x, (utf8Bytes x).map UInt8.toBitVec⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv, ac_pre_ext _ _ _ _,
    ⟨⟨hok, hg, hp⟩, rfl, hl⟩, ⟨hacc.1, hacc.2.1.2, hacc.2.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  show (GenMadePost2 _ _ _ _ _ _ _ ∗ _) ∗ _ ⊢ _
  refine Entails.trans (ac_post_ext _ _ _) ?_
  have hbk : ∀ h st', y.st.internSC2 x = some (h, st') → BvarOK st' y.vi.bv :=
    fun _ _ e => bvarOK_of_internC2 (v := .s x) hok.wf hb (by intro i e'; cases e') e
  exact genPost_liftGGeo i0 (model := fun st _ => st.internSC2 x) y hgeo rfl hbk (fun _ hw => hw)
    hacc.2.1.2 hacc.2.1.1 (fun _ _ e hg hpad => Store.PadsOK2.internC2_ok hok rfl e hg hpad) rfl

/-- **`st_mk_strlit` at `wTg i0`**, in the tables form `mkStrLitVC` (the fixed model `mkStrLit2 = intern2`, the pad
fact at the returned handle). -/
theorem strLit_vcG (i0 : StoreTImg)
    (h : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit"))
    (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkStrLitVC (ConLecheX86.F2.Compose.Bridge.wTg i0) lr).Meets 0
      (Kraken.Labels.label! "st_mk_strlit") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hlr, hs⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, lr⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv, ac_pre_ext _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hlr, hs, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  show (GenMadePost2 _ _ _ _ _ _ _ ∗ _) ∗ _ ⊢ _
  refine Entails.trans (ac_post_ext _ _ _) ?_
  exact genPost_liftGeo i0 (model := fun st t => st.mkStrLit2 t.regs.rdi.toBitVec.toNat)
    (v := .e (.strLit (rg t.noMem.regs.rdi))) y hgeo rfl hok hb (by intro _ e; cases e) (fun _ hw => hw)
    hacc.2.1.2 hacc.2.1.1 rfl

/-- **`st_mk_natlit` at `wTg i0`**, in the tables form `mkNatLitVC` (the model `mkNatLitC2 = internC2`, which is
`intern2` at a literal below `2^64`; the pad fact at the returned handle). -/
theorem natLit_vcG (i0 : StoreTImg)
    (h : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkNatLitVC (ConLecheX86.F2.Compose.Bridge.wTg i0) lr).Meets 0
      (Kraken.Labels.label! "st_mk_natlit") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hlr⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, lr⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv, ac_pre_ext _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hlr, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  show (GenMadePost2 _ _ _ _ _ _ _ ∗ _) ∗ _ ⊢ _
  refine Entails.trans (ac_post_ext _ _ _) ?_
  have hbk : ∀ h st', y.st.mkNatLitC2 (rg t.noMem.regs.rdi) = some (h, st') → BvarOK st' y.vi.bv :=
    fun _ _ e => bvarOK_of_internC2 (v := .e (.natLit (rg t.noMem.regs.rdi))) hok.wf hb
      (by intro i e'; cases e') e
  have hpz : ∀ (s : MachineData) st' img', y.st.mkNatLitC2 (rg t.noMem.regs.rdi) =
      some (s.regs.rax.toBitVec.toNat, st') → Grow2 y.img img' → Pad02 y.img img' s.regs.rax.toBitVec.toNat →
      Store.PadsOK2 y.st y.img.us → Store.PadsOK2 st' img'.us := by
    intro s st' img' e hgr hpad
    rw [Store.mkNatLitC2_small (BitVec.isLt _)] at e
    exact Store.PadsOK2.intern2_ok hok e hgr hpad
  exact genPost_liftGGeo i0 (model := fun st t => st.mkNatLitC2 t.regs.rdi.toBitVec.toNat) y hgeo rfl hbk
    (fun _ hw => hw) hacc.2.1.2 hacc.2.1.1 (hpz _) rfl

/-- **`st_intern_str` on any byte string at `wTg i0`**, in the tables form `internBytesVC` (the chunk model
`internBC2`, the pad fact at the placement). -/
theorem internBytes_vcG (i0 : StoreTImg)
    (h : ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (b : ByteArray) :
    (ConLecheX86.F2.Prove.Store.internBytesVC (ConLecheX86.F2.Compose.Bridge.wTg i0) b).Meets 0
      (Kraken.Labels.label! "st_intern_str") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hl⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, b, b.data.toList.map UInt8.toBitVec⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv, ac_pre_ext _ _ _ _,
    ⟨⟨hok, hg, hp⟩, rfl, hl⟩, ⟨hacc.1, hacc.2.1.2, hacc.2.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  show (GenMadePost2 _ _ _ _ _ _ _ ∗ _) ∗ _ ⊢ _
  refine Entails.trans (ac_post_ext _ _ _) ?_
  have hne : ∀ i, bytesNode b ≠ .e (.bvar i) := by
    intro i e'
    rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, -, hs⟩ | ⟨-, hs⟩ <;> rw [hs] at e' <;> cases e'
  have hgv : genVar (bytesNode b) = true := by
    rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, -, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;> rfl
  have hbk : ∀ h st', y.st.internBC2 b = some (h, st') → BvarOK st' y.vi.bv :=
    fun _ _ e => bvarOK_of_internC2 (v := bytesNode b) hok.wf hb hne e
  exact genPost_liftGGeo i0 (model := fun st _ => st.internBC2 b) y hgeo rfl hbk (fun _ hw => hw)
    hacc.2.1.2 hacc.2.1.1 (fun _ _ e hg hpad => Store.PadsOK2.internC2_ok hok hgv e hg hpad) rfl

/-- **`st_mk_bytelit` at `wTg i0`**, in the tables form `mkByteLitVC` (the fixed model `mkByteLit2 = intern2`, the pad
fact at the returned handle). -/
theorem byteLit_vcG (i0 : StoreTImg)
    (h : ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 (Kraken.Labels.label! "st_mk_bytelit"))
    (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkByteLitVC (ConLecheX86.F2.Compose.Bridge.wTg i0) lr).Meets 0
      (Kraken.Labels.label! "st_mk_bytelit") := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨hok, ⟨⟨hb, hg, hp⟩, hgeo⟩, hlr, hs⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi.gen, rg t.noMem.regs.rdi, lr⟩,
    BvarCells t.noMem.regs.r14.toBitVec y.vi.bv, ac_pre_ext _ _ _ _,
    ⟨⟨hok, hg, hp⟩, hlr, hs, rfl⟩, ⟨hacc.1, hacc.2.1.2⟩,
    fun _ => ?_, fun _ _ => trivial, fun _ _ he => ends_of_maker y he⟩
  show (GenMadePost2 _ _ _ _ _ _ _ ∗ _) ∗ _ ⊢ _
  refine Entails.trans (ac_post_ext _ _ _) ?_
  exact genPost_liftGeo i0 (model := fun st t => st.mkByteLit2 t.regs.rdi.toBitVec.toNat)
    (v := .e (.strLit (rg t.noMem.regs.rdi + byteMark))) y hgeo rfl hok hb (by intro _ e; cases e) (fun _ hw => hw)
    hacc.2.1.2 hacc.2.1.1 rfl

/-! ## Rows 11-13: at the front's view with the places of `i0`, every reservation -/

/-- **Row 11 `internStrVC_geo`**: `st_intern_str` in the tables
form at `tabsWithOk (frontT M) (geoP M i0)`, for every string `x` and reservation `d`. -/
theorem internStrVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (d : Nat) (x : String) :
    (ConLecheX86.F2.Prove.Store.internStrVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V x).Meets d (Kraken.Labels.label! "st_intern_str") :=
  ConLecheX86.Compose.Bridge.B11.meets_any (mk_geo M i0 (internStr_vcG i0.1 h x)) d

/-- **Row 12 `mkStrLitVC_geo`**: `st_mk_strlit` in the tables form
at `tabsWithOk (frontT M) (geoP M i0)`, for every literal word `lr` and reservation `d`. -/
theorem mkStrLitVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit"))
    (d : Nat) (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkStrLitVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V lr).Meets d (Kraken.Labels.label! "st_mk_strlit") :=
  ConLecheX86.Compose.Bridge.B11.meets_any (mk_geo M i0 (strLit_vcG i0.1 h lr)) d

/-- **Row 13 `mkNatLitVC_geo`**: `st_mk_natlit` in the tables form
at `tabsWithOk (frontT M) (geoP M i0)`, for every literal word `lr` and reservation `d`. -/
theorem mkNatLitVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (d : Nat) (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkNatLitVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V lr).Meets d (Kraken.Labels.label! "st_mk_natlit") :=
  ConLecheX86.Compose.Bridge.B11.meets_any (mk_geo M i0 (natLit_vcG i0.1 h lr)) d

/-- `st_intern_str` on any byte string `b` in the tables form at `tabsWithOk (frontT M) (geoP M i0)`, for every
reservation `d`. -/
theorem internBytesVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (d : Nat) (b : ByteArray) :
    (ConLecheX86.F2.Prove.Store.internBytesVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V b).Meets d (Kraken.Labels.label! "st_intern_str") :=
  ConLecheX86.Compose.Bridge.B11.meets_any (mk_geo M i0 (internBytes_vcG i0.1 h b)) d

/-- `st_mk_bytelit` in the tables form at `tabsWithOk (frontT M) (geoP M i0)`, for every literal word `lr` and
reservation `d`. -/
theorem mkByteLitVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 (Kraken.Labels.label! "st_mk_bytelit"))
    (d : Nat) (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkByteLitVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V lr).Meets d (Kraken.Labels.label! "st_mk_bytelit") :=
  ConLecheX86.Compose.Bridge.B11.meets_any (mk_geo M i0 (byteLit_vcG i0.1 h lr)) d

end ConLecheX86.F2.Prove.F10.BiInit.GeoLit
