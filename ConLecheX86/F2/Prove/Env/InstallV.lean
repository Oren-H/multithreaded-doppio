import ConLecheX86.F2.Prove.Env.InstallCvDefs
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Acc2
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Env.InstallV

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreCells2 StoreAcc2 HotCells HotCellsApp2 HotOK pack HotCellsLam2 HotCellsPi2)
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (WkSlots LitView WkLitNames instStep hsl_wk)
open ConLecheX86.Prove.Env.Halves (halves join32 length_join32 u32At_join32)
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.F2.Prove.Env.InstallBlock (vcells)
open ConLecheX86.Prove.Env.InstallV (meets_refine_res getD_app_left getD_app_right getD_take_lt fld_extract lim_eq
  eb_split KindRegs kindAt_regs LsOK laid_cv)

namespace ConLecheX86.F2.Prove.Env.InstallV

/-! ## The store and the view after `setLitRes` -/

theorem storeImgOK_setLitRes {st : Store} {img : StoreImg2} (h : StoreImgOK2 st img) (a : Bool) (b : Bool × Bool) :
    StoreImgOK2 (st.setLitRes a b) img :=
  { wf2 := ConLecheX86.Link.setLitRes_WF2 h.wf2 a b
    arena := ⟨h.arena.len, h.arena.unit0, h.arena.unit1, h.arena.node, h.arena.fvr⟩
    top := h.top
    limit := h.limit
    tapp := ⟨h.tapp.lg_pos, h.tapp.lg_le, h.tapp.len, h.tapp.count, h.tapp.limit, h.tapp.limit_lt, h.tapp.sound,
      h.tapp.complete⟩
    tlam := ⟨h.tlam.lg_pos, h.tlam.lg_le, h.tlam.len, h.tlam.count, h.tlam.limit, h.tlam.limit_lt, h.tlam.sound,
      h.tlam.complete⟩
    tpi := ⟨h.tpi.lg_pos, h.tpi.lg_le, h.tpi.len, h.tpi.count, h.tpi.limit, h.tpi.limit_lt, h.tpi.sound,
      h.tpi.complete⟩ }

theorem envRep_setLitRes {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hR : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (a : Bool) (b : Bool × Bool) :
    ConLecheX86.F2.Prove.Env.EnvRep (st.setLitRes a b) V img e :=
  { et_pos := hR.et_pos, et_le := hR.et_le, ews_cap := hR.ews_cap, rt_le := hR.rt_le, eb_geom := hR.eb_geom,
    rb_geom := hR.rb_geom, ob_geom := hR.ob_geom,
    ows_len := hR.ows_len, mws_len := hR.mws_len, rws_len := hR.rws_len, off_len := hR.off_len,
    off_pos := hR.off_pos, off_mono := hR.off_mono, crec := hR.crec, word := hR.word, decl_name := hR.decl_name,
    own_decl := hR.own_decl, name := hR.name, tile := hR.tile, own := hR.own, tables := hR.tables,
    tables_in := hR.tables_in, n_le := hR.n_le, ovl_len := hR.ovl_len, ovl := hR.ovl, map := hR.map,
    probe := hR.probe, fresh := hR.fresh, laid := hR.laid, w0 := hR.w0, thm0 := hR.thm0 }

/-! ## The CREC's words -/

/-- The six header words of a CREC written by `env_install_cv` for the machine ghost `m`: c0 = `k | size << 32`,
c1 = `n | (et + 6) << 32`, c2 = `ty | x << 32`, c3 = `w3`, c4 = c5 = 0. -/
def hdr6 (k ty x : Nat) (w3 : BitVec 64) (m : InstallCv.Args) : List (BitVec 64) :=
  [pack k (InstallCv.size m), pack m.n (m.et + 6), pack ty x, w3, 0#64, 0#64]

/-- The CREC's words: the header and the u32 lps list. -/
def crecW (k ty x : Nat) (w3 : BitVec 64) (m : InstallCv.Args) : List (BitVec 64) :=
  hdr6 k ty x w3 m ++ join32 (InstallCv.cells m)

/-! ## The ghost values and the contract -/

/-- The ghost values of a call at the view: the store, the table and the well-known names; the images; the H cells;
the word at `S + 704`; the u32 cells at `rsi`; the constant `c` to install. -/
structure CvVArgs where
  st : Store
  E : EnvT
  wk : Wk
  img : StoreImg2
  e : EnvImg
  hs : List (BitVec 32)
  lr : BitVec 64
  ls : List (BitVec 32)
  c : CInfoH

/-- What the caller establishes: the store image, the ENV view of `E` (no overlay), the name a name node that `E`
does not declare, the H area holding the well-known names (at least 23 slots), the fifteen literal names name nodes,
the byte `S_LIT_RES` standing for the store's three bits. -/
def CvPre (y : CvVArgs) : Prop :=
  StoreImgOK2 y.st y.img ∧ ConLecheX86.F2.Prove.Env.EnvRep y.st (EnvV.ofT y.E y.wk) y.img y.e ∧
    (∃ v, y.st.node? y.c.cv.name = some (.n v)) ∧ y.E.declared y.st y.c.cv.name = false ∧
    WkSlots y.hs y.wk ∧ WkLitNames y.st y.wk ∧ 101 ≤ y.hs.length ∧ LitView y.st y.lr

namespace CvVArgs

/-- The machine contract's ghost values. -/
def mx (y : CvVArgs) : InstallCv.Args :=
  ⟨y.img.us, y.hs, y.lr, y.e.eb, y.e.et, y.e.ews.drop y.e.et, y.ls, y.c.cv.name⟩

theorem mx_us (y : CvVArgs) : y.mx.us = y.img.us := rfl
theorem mx_hs (y : CvVArgs) : y.mx.hs = y.hs := rfl
theorem mx_lr (y : CvVArgs) : y.mx.lr = y.lr := rfl
theorem mx_eb (y : CvVArgs) : y.mx.eb = y.e.eb := rfl
theorem mx_et (y : CvVArgs) : y.mx.et = y.e.et := rfl
theorem mx_fr (y : CvVArgs) : y.mx.fr = y.e.ews.drop y.e.et := rfl
theorem mx_n (y : CvVArgs) : y.mx.n = y.c.cv.name := rfl

/-- The store after the install (M4a's `installH`: `instStep`). -/
def st' (y : CvVArgs) : Store := (instStep y.wk (y.st, y.E) y.c).1
/-- The table after the install. -/
def E' (y : CvVArgs) : EnvT := (instStep y.wk (y.st, y.E) y.c).2
/-- The store image with the name word of `c` (unit `name + 4`) set to the CREC's offset. -/
def img' (y : CvVArgs) : StoreImg2 := ConLecheX86.F2.Prove.Env.nameImg y.img y.c.cv.name y.e.et
/-- The ENV words after an install of the CREC words `W` at the old top. -/
def ewsW (y : CvVArgs) (W : List (BitVec 64)) : List (BitVec 64) :=
  y.e.ews.take y.e.et ++ (W ++ (y.e.ews.drop y.e.et).drop (InstallCv.size y.mx))
/-- The word at `S + 704` after the install. -/
def lr' (y : CvVArgs) : BitVec 64 :=
  ConLecheX86.F2.Prove.Env.LitRes.litWord y.lr (ConLecheX86.F2.Prove.Env.setNW y.img.us y.c.cv.name y.e.et) y.hs
    y.c.cv.name

end CvVArgs

def restCv (S : BitVec 64) (img : StoreImg2) (e : EnvImg) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws) ∗ (e.eb ↦₆₄* e.ews.take e.et)

variable [XHost]

/-! ## The cells -/

theorem crec_length (t : MachineData) (x : InstallCv.Args) (hcl : InstallCv.cnt x + 1 ≤ x.ls.length) :
    (InstallCv.crec t x).length = InstallCv.size x := by
  have hev := InstallCv.cells_even x hcl
  have hlc := InstallCv.cells_len x hcl
  unfold InstallCv.crec InstallCv.hdr
  rw [List.length_append, length_join32 _ hev, hlc]
  simp only [List.length_cons, List.length_nil]
  unfold InstallCv.size; omega

theorem crecW_length (k ty x : Nat) (w3 : BitVec 64) (m : InstallCv.Args)
    (hcl : InstallCv.cnt m + 1 ≤ m.ls.length) : (crecW k ty x w3 m).length = InstallCv.size m := by
  have hev := InstallCv.cells_even m hcl
  have hlc := InstallCv.cells_len m hcl
  unfold crecW hdr6
  rw [List.length_append, length_join32 _ hev, hlc]
  simp only [List.length_cons, List.length_nil]
  unfold InstallCv.size; omega

omit [XHost] in
theorem ewsW_length (y : CvVArgs) (W : List (BitVec 64)) (het : y.e.et ≤ y.e.ews.length)
    (hW : W.length = InstallCv.size y.mx) (hsz : InstallCv.size y.mx ≤ (y.e.ews.drop y.e.et).length) :
    (y.ewsW W).length = y.e.ews.length := by
  unfold CvVArgs.ewsW
  rw [List.length_append, List.length_append, hW, List.length_drop, List.length_take, List.length_drop]
  rw [List.length_drop] at hsz
  omega

/-! ## The model side -/

omit [XHost] in
/-- A literal slot's handle is a name node: its word (units `+4`, `+5`) is inside the arena. -/
theorem litSlot_lt {st : Store} {img : StoreImg2} {hs : List (BitVec 32)} {wk : Wk} (hok : StoreImgOK2 st img)
    (hW : WkSlots hs wk) (hWn : WkLitNames st wk) : ∀ i ∈ litSlots, hsl hs i + 5 ≤ img.us.length := by
  intro i hi
  obtain ⟨k, hk, hki⟩ : ∃ k : WkN, k.idx = i ∧ k.idx ∈ litSlots := by
    simp only [litSlots, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.natName, rfl, by decide⟩
    · exact ⟨.natZeroName, rfl, by decide⟩
    · exact ⟨.natSuccName, rfl, by decide⟩
    · exact ⟨.byteArrayName, rfl, by decide⟩
    · exact ⟨.byteArrayMkName, rfl, by decide⟩
    · exact ⟨.arrayName, rfl, by decide⟩
    · exact ⟨.arrayMkName, rfl, by decide⟩
    · exact ⟨.uint8Name, rfl, by decide⟩
    · exact ⟨.uint8OfNatName, rfl, by decide⟩
    · exact ⟨.listName, rfl, by decide⟩
    · exact ⟨.listNilName, rfl, by decide⟩
    · exact ⟨.listConsName, rfl, by decide⟩
    · exact ⟨.stringName, rfl, by decide⟩
    · exact ⟨.stringOfByteArrayName, rfl, by decide⟩
    · exact ⟨.charOfNatName, rfl, by decide⟩
  obtain ⟨v, hv⟩ := hWn _ hki k rfl
  rw [← hk, hsl_wk hW]
  have := ConLecheX86.F2.Prove.Env.name_word_lt hok hv
  simp only [Handle] at this
  omega

/-- **The install is installH's, and the images it leaves have `PushOK`'s shape**. -/
theorem model_WP (y : CvVArgs) (k ty x : Nat) (w3 : BitVec 64) (hn32 : y.c.cv.name < 2 ^ 32)
    (hk32 : k < 2 ^ 32) (hc32 : ty < 2 ^ 32) (h832 : x < 2 ^ 32) (hty : ty = y.c.cv.type)
    (hkind : KindRegs k x w3 y.c) (hls : LsOK y.ls y.c.cv.lps) (hpre : CvPre y)
    (hsz : InstallCv.size y.mx ≤ (y.e.ews.drop y.e.et).length) :
    ConLecheX86.F2.Prove.Env.InstallQuot.PushOK y.img y.e y.c y.img'
        { installImg y.e (y.ewsW (crecW k ty x w3 y.mx)) (InstallCv.size y.mx) with off := y.e.off } ∧
      (StoreImgOK2 y.st' y.img' ∧
        ConLecheX86.F2.Prove.Env.EnvRep y.st' (EnvV.ofT y.E' y.wk) y.img'
          (installImg y.e (y.ewsW (crecW k ty x w3 y.mx)) (InstallCv.size y.mx)) ∧
        LitView y.st' y.lr') := by
  obtain ⟨hok, hR, ⟨v, hnode⟩, hfresh, hW, hWn, hhs, hL⟩ := hpre
  have het := hR.et_le
  have hcap := hR.ews_cap
  have hpos := hR.et_pos
  have hcnt : InstallCv.cnt y.mx = y.c.cv.lps.length := hls.1
  have hcl : InstallCv.cnt y.mx + 1 ≤ y.ls.length := by rw [hcnt]; exact hls.2.1
  have hsz' : y.e.et + InstallCv.size y.mx ≤ y.e.ews.length := by rw [List.length_drop] at hsz; omega
  have hs7 : 7 ≤ InstallCv.size y.mx := by unfold InstallCv.size; omega
  have hs32 : InstallCv.size y.mx < 2 ^ 32 := by omega
  have het32 : y.e.et + 6 < 2 ^ 32 := by omega
  have hw : ∀ j, (y.ewsW (crecW k ty x w3 y.mx)).getD (y.e.et + j) 0 =
      (crecW k ty x w3 y.mx ++ (y.e.ews.drop y.e.et).drop (InstallCv.size y.mx)).getD j 0 := by
    intro j
    have := getD_app_right (y.e.ews.take y.e.et)
      (crecW k ty x w3 y.mx ++ (y.e.ews.drop y.e.et).drop (InstallCv.size y.mx)) j (0 : BitVec 64)
    rw [List.length_take, Nat.min_eq_left het] at this
    exact this
  have h0 : (y.ewsW (crecW k ty x w3 y.mx)).getD y.e.et 0 = pack (k) (InstallCv.size y.mx) := by
    have := hw 0
    rw [Nat.add_zero] at this
    rw [this]; rfl
  have h1 : (y.ewsW (crecW k ty x w3 y.mx)).getD (y.e.et + 1) 0 = pack y.c.cv.name (y.e.et + 6) := by rw [hw]; rfl
  have h2 : (y.ewsW (crecW k ty x w3 y.mx)).getD (y.e.et + 2) 0 =
      pack (ty) (x) := by rw [hw]; rfl
  have h3 : (y.ewsW (crecW k ty x w3 y.mx)).getD (y.e.et + 3) 0 = w3 := by rw [hw]; rfl
  have h5 : (y.ewsW (crecW k ty x w3 y.mx)).getD (y.e.et + 5) 0 = 0#64 := by rw [hw]; rfl
  have hu : ∀ m, m ≤ InstallCv.cnt y.mx → u32At (y.ewsW (crecW k ty x w3 y.mx)) (y.e.et + 6) m = (y.ls.getD m 0#32).toNat := by
    intro m hm
    have hev := InstallCv.cells_even y.mx hcl
    have hlc := InstallCv.cells_len y.mx hcl
    have hlj := length_join32 _ hev
    have hm2 : m < (InstallCv.cells y.mx).length := by rw [hlc]; unfold InstallCv.size; omega
    have hh : (hdr6 k ty x w3 y.mx).length = 6 := rfl
    unfold u32At
    rw [show y.e.et + 6 + m / 2 = y.e.et + ((hdr6 k ty x w3 y.mx).length + m / 2) by rw [hh]; omega, hw,
      crecW, List.append_assoc, getD_app_right, getD_app_left _ (by rw [hlj]; omega), fld_extract,
      u32At_join32 _ hev m hm2]
    have hcl' : InstallCv.cnt y.mx + 1 ≤ y.mx.ls.length := hcl
    unfold InstallCv.cells
    rw [getD_app_left _ (by rw [List.length_take]; omega), getD_take_lt _ _ (by omega)]
    rfl
  have hl0 : u32At (y.ewsW (crecW k ty x w3 y.mx)) (y.e.et + 6) 0 = y.c.cv.lps.length := by
    rw [hu 0 (Nat.zero_le _)]; exact hls.1
  have hli : ∀ i (hi : i < y.c.cv.lps.length), u32At (y.ewsW (crecW k ty x w3 y.mx)) (y.e.et + 6) (i + 1) = y.c.cv.lps[i] := by
    intro i hi
    rw [hu (i + 1) (by omega)]
    exact hls.2.2 i hi
  have hfl2 : ConLecheX86.Prove.Store.fld ((y.ewsW (crecW k ty x w3 y.mx)).getD (y.e.et + 2) 0) 0 32 = y.c.cv.type := by
    rw [h2, fld_pack_lo hc32 h832]; exact hty
  have hk : KindAt (y.ewsW (crecW k ty x w3 y.mx)) (y.e.et + cvSize y.c.cv.lps.length) y.e.et y.c :=
    kindAt_regs h0 h2 h3 hk32 hs32 hc32 h832 hkind
  have hcrec := crecOK_cv hn32 het32 h1 hfl2 hl0 hli hk
  have hsizeEq : cvSize y.c.cv.lps.length = InstallCv.size y.mx := by
    unfold cvSize listWords InstallCv.size; rw [hcnt]
  rw [hsizeEq] at hcrec
  have hbelow : AgreeBelow y.e.ews (y.ewsW (crecW k ty x w3 y.mx)) y.e.et := by
    intro j hj
    unfold CvVArgs.ewsW
    rw [getD_app_left _ (by rw [List.length_take]; omega), getD_take_lt _ _ hj]
  have hsize : crecSize (y.ewsW (crecW k ty x w3 y.mx)) y.e.et = InstallCv.size y.mx := crecSize_pack h0 hk32 hs32
  have hc5 : c5Of (y.ewsW (crecW k ty x w3 y.mx)) y.e.et = 0 := c5Of_zero h5
  have hlaid : ConLecheX86.Prove.Env.Laid.LaidOut (y.ewsW (crecW k ty x w3 y.mx)) y.e.et y.c := by
    have hfl1 : ConLecheX86.Prove.Store.fld ((y.ewsW (crecW k ty x w3 y.mx)).getD (y.e.et + 1) 0) 32 32 =
        y.e.et + 6 := by
      rw [h1, fld_pack_hi hn32 het32]
    refine laid_cv hkind (by rw [hsize]; omega) hfl1 ?_ hcrec.kind
    rw [hsize, ← hsizeEq]; unfold cvSize; omega
  have hthm0 : kindOf (y.ewsW (crecW k ty x w3 y.mx)) y.e.et = 3 →
      u32At (y.ewsW (crecW k ty x w3 y.mx)) (y.e.et + 2) 1 = 0 := by
    intro h3
    have hk3 : ckOf y.c = 3 := hcrec.kind.symm.trans h3
    have hx0 : x = 0 := by
      cases hc : y.c <;> rw [hc] at hk3 hkind <;> first | exact hkind.2 | simp [ckOf] at hk3
    unfold u32At
    rw [show y.e.et + 2 + 1 / 2 = y.e.et + 2 by omega, h2, hx0]
    exact fld_pack_hi hc32 (by decide)
  have hrz : kindOf (y.ewsW (crecW k ty x w3 y.mx)) y.e.et = 6 →
      (ConLecheX86.Prove.Env.Laid.rulesExtent (y.ewsW (crecW k ty x w3 y.mx)) y.e.et).2 ≠ 0 := by
    intro h6
    have hk6 : ckOf y.c = 6 := hcrec.kind.symm.trans h6
    exfalso
    cases hc : y.c <;> rw [hc] at hk6 hkind <;> first | exact hkind | simp [ckOf] at hk6
  obtain ⟨hok1, hR1⟩ :=
    ConLecheX86.F2.Prove.Env.EnvRep.install hR hok hnode hfresh hsz'
      (ewsW_length y _ het (crecW_length k ty x w3 y.mx hcl) hsz) hbelow hcrec hsize hc5 hlaid hthm0
  have hnw := ConLecheX86.F2.Prove.Env.name_word_lt hok hnode
  simp only [Handle] at hnw
  have hnw4 : y.c.cv.name + 4 < y.img.us.length := by simp only [Handle]; omega
  have hLI : ConLecheX86.F2.Prove.Env.Block.LitInv (y.E.pushConst y.st y.c).1 (y.E.pushConst y.st y.c).2
      (ConLecheX86.F2.Prove.Env.Block.setNW y.img.us y.c.cv.name y.e.et) :=
    ConLecheX86.F2.Prove.Env.Block.litInv_step (ConLecheX86.F2.Prove.Env.Block.litInv_entry hR) hR.et_pos
      (by omega) hnw4
  have hewsl : (y.ewsW (crecW k ty x w3 y.mx)).length = y.e.ews.length :=
    ewsW_length y _ het (crecW_length k ty x w3 y.mx hcl) hsz
  refine ⟨⟨rfl, rfl, hewsl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbelow, ?_, ?_, hcrec, hc5, ?_⟩,
    ?_, ?_, ConLecheX86.F2.Prove.Env.Block.lit_step hLI hW hWn hL⟩
  ·
    show y.e.et + InstallCv.size y.mx = y.e.et + crecSize (y.ewsW (crecW k ty x w3 y.mx)) y.e.et
    rw [hsize]
  ·
    show y.e.et + InstallCv.size y.mx ≤ y.e.ews.length
    exact hsz'
  ·
    exact ⟨hlaid, hthm0, hrz⟩
  · show StoreImgOK2 (instStep y.wk (y.st, y.E) y.c).1 (ConLecheX86.F2.Prove.Env.nameImg y.img y.c.cv.name y.e.et)
    unfold instStep
    dsimp only
    split
    · exact storeImgOK_setLitRes hok1 _ _
    · exact hok1
  · show ConLecheX86.F2.Prove.Env.EnvRep (instStep y.wk (y.st, y.E) y.c).1
      (EnvV.ofT (instStep y.wk (y.st, y.E) y.c).2 y.wk)
      (ConLecheX86.F2.Prove.Env.nameImg y.img y.c.cv.name y.e.et)
      (installImg y.e (y.ewsW (crecW k ty x w3 y.mx)) (InstallCv.size y.mx))
    unfold instStep
    dsimp only
    split
    · exact envRep_setLitRes hR1 _ _
    · exact hR1

/-! ## The contract is met -/

end ConLecheX86.F2.Prove.Env.InstallV
