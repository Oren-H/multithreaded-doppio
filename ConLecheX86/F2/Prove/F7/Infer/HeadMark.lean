import ConLecheX86.F2.Prove.F7.Infer.HeadCuts
import ConLecheX86.F2.Prove.F7.Infer.RawEnd
import ConLecheX86.F2.Prove.F7.Infer.AppApp
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Prove.F5c.ILPTopIdl
import ConLecheX86.F2.Prove.UwL.RD1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.Head (rawF)
open ConLecheX86.F2.Prove.F5c.ILPTop (lvl_fact rdTagU rdNameU rdU32)
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

theorem ult_tE {x y : BitVec 64} (h : x.ult y = true) : x.toNat < y.toNat := by simpa [BitVec.ult] using h

theorem ult_fE {x y : BitVec 64} (h : x.ult y = false) : y.toNat ≤ x.toNat := by simpa [BitVec.ult] using h

/-- The u32 cell `m` of the words at `B`. -/
theorem rdCellE {P F : SepProp} {B ea : BitVec 64} {ws : List (BitVec 64)} {m : Nat} (h : P ⊢ (B ↦₆₄* ws) ∗ F)
    (hea : (ea - B).toNat = 4 * m) (hm : m / 2 < ws.length) : MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (u32Of ws m)) := by
  have hr := MemRd.of_words64_in_at (w := .W32) h hea (by show 4 * m % 8 + 4 ≤ 8; omega) (by omega)
  have e1 : 4 * m / 8 = m / 2 := by omega
  have e2 : 8 * (4 * m % 8) = 32 * (m % 2) := by omega
  have e : BitVec.setWidth 32 (ws.getD (4 * m / 8) 0#64 >>> (8 * (4 * m % 8))) = BitVec.ofNat 32 (u32Of ws m) := by
    rw [e1, e2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u32Of, Nat.shiftRight_eq_div_pow]
    have : (ws.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  exact e ▸ hr

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

/-- The entry's registers at another machine state with the same ones. -/
theorem HdRegs.same {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {a : HA} {q q' : MachineData} (h : HdRegs W n y t a q)
    (h1 : q'.regs.rbp = q.regs.rbp) (h2 : q'.regs.rsp = q.regs.rsp) (h3 : q'.df = q.df) (h4 : Kept t q') (h5 : q'.regs.r14 = q.regs.r14)
    (h6 : q'.regs.r15 = q.regs.r15) (h7 : q'.regs.r12 = q.regs.r12) (h8 : q'.regs.rdi = q.regs.rdi) (h9 : q'.regs.rsi = q.regs.rsi)
    (h10 : q'.regs.rdx = q.regs.rdx) (h11 : q'.regs.r13 = q.regs.r13) : HdRegs W n y t a q' :=
  { geo := h.geo.same W h1 h2 h3 h4 h5 h6 h7
    app := h.app
    rdi := by rw [h8]; exact h.rdi
    rsi := by rw [h9]; exact h.rsi
    rdx := by rw [h10]; exact h.rdx
    r13 := by rw [h11]; exact h.r13 }

variable {W}

/-- The arena apart. -/
theorem rm_us (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (hd : Handle) (q : MachineData) :
    ∃ F, RawMem W y R ra t g hd freeW q ⊢ X86WP.Heap.pointsToWords32 y.B g.x.img.us ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold RawMem
    rw [KCells_eq]
    xent

/-- The words of the environment's table apart. -/
theorem rm_ews (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (hd : Handle) (q : MachineData) :
    ∃ F, RawMem W y R ra t g hd freeW q ⊢ (g.x.env.eb ↦₆₄* g.x.env.ews) ∗ F := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold RawMem
    rw [KCells_eq]
    unfold KRest
    rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    unfold ConLecheX86.Prove.Env.EnvCells
    xent

variable (W)

set_option maxHeartbeats 4000000 in
/-- **`infer_body__ridl`**: one pair. -/
theorem r_ridl {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (a : HA) (nm us : Handle)
    (vs : List Handle) (c : CInfoH) (o j : Nat) :
    (ecuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.ridl a nm us vs c o j) := by
  xenter hk
  obtain ⟨hR, hC, hbx, hj, hcx, h9, h10, h11, hown⟩ := hpre
  have hG := hR.geo
  obtain ⟨hS, hB, -, -, -, -, -, -, -, -⟩ := hG.ent
  have hacc := hG.acc
  have hrep := hG.rep
  dsimp only [HA.g] at hacc hrep
  have hok := hrep.1
  have henv : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.rep
  have h15' : s.regs.r15.toBitVec = y.B := by rw [hG.r15]; exact hB
  obtain ⟨hcnt, hfitl, hoffl, hnames, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hC.crec henv.et_le
  obtain ⟨-, -, -, -, -, hus32, husd, -⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok hC.view
  obtain ⟨usL, hvl, -, hnl32, htopl, -, hcell, hall⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hok husd
  rw [hC.lvls] at hvl
  obtain rfl := Option.some.inj hvl
  have hEw : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hebl := henv.eb_geom.2
  have hewc := henv.ews_cap
  have hlen := hC.len
  have htop' : y.x.img.top ≤ y.x.img.us.length := by
    have h1 := hok.wf2.top_le
    have h2 := hok.arena.len
    have h3 := hok.top
    omega
  have husl4 : 4 * y.x.img.us.length < 2 ^ 64 := by
    have h1 := hok.wf2.cap_le
    have h2 := hok.arena.len
    omega
  obtain ⟨F1, hF1⟩ := rm_us y R ra t (a.g y) (y.σ.store.lbr y.a.i) s
  obtain ⟨F2, hF2⟩ := rm_ews y R ra t (a.g y) (y.σ.store.lbr y.a.i) s
  rw [← h15'] at hF1
  dsimp only [HA.g] at hF1 hF2
  have hu32 : @LT.lt Nat _ (vs.getD j 0) (2 ^ 32) := by rw [← hcell j hj]; exact BitVec.isLt _
  have hk32 : @LT.lt Nat _ (c.cv.lps.getD j 0) (2 ^ 32) := by
    rw [← show u32Of y.x.env.ews (2 * nmsAt W y o + 1 + j) = c.cv.lps.getD j 0 from hnames j (by omega)]; exact ConLecheX86.F2.Prove.F5c.ILPTop.u32Of_lt _ _
  obtain ⟨lv, hlv, htag, hv3, -, hpar⟩ := lvl_fact hok (hall (vs.getD j 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem _))
  have hBl := s.regs.r15.toBitVec.isLt
  have hEl := y.x.env.eb.isLt
  have he1 : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * (us + 4 + j) := by
    rw [h11]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hcx]
    omega
  have hm1 := rdU32 (L := vs) (i := j) hF1 he1 (by omega) (hcell j hj)
  have hr1 : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := RdOK.within hBw (by rw [he1]; omega)
  have he2 : (s.regs.r10.toBitVec + s.regs.rcx.toBitVec * 4#64 - y.x.env.eb).toNat = 4 * (2 * nmsAt W y o + 1 + j) := by
    have hfitl' : 2 * nmsAt W y o + 1 + c.cv.lps.length ≤ 2 * y.x.env.ews.length := hfitl
    rw [h10]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hcx]
    omega
  have hfitl' : 2 * nmsAt W y o + 1 + c.cv.lps.length ≤ 2 * y.x.env.ews.length := hfitl
  have hm2 := rdCellE (m := 2 * nmsAt W y o + 1 + j) hF2 he2 (by omega)
  rw [show u32Of y.x.env.ews (2 * nmsAt W y o + 1 + j) = c.cv.lps.getD j 0 from hnames j (by omega)] at hm2
  have hr2 : RdOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := RdOK.within_wr hEw (by rw [he2]; omega)
  have hw9 : (BitVec.setWidth 64 (BitVec.ofNat 32 (vs.getD j 0))).toNat = vs.getD j 0 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hm3 := rdTagU hF1 hw9 (by omega) (by omega)
  have hr3 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (vs.getD j 0)) * 4#64) 1 := RdOK.within hBw (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; omega)
  have hm4 := rdNameU hF1 hw9 (by omega) (by omega) rfl
  have hr4 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (vs.getD j 0)) * 4#64 + 8#64) 4 := RdOK.within hBw (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; omega)
  rw [hw9] at hm3
  have htg : BitVec.setWidth 8 (y.x.img.us.getD (vs.getD j 0) 0#32) = BitVec.ofNat 8 (tagOf (.l lv)) := by
    have htag' : (y.x.img.us.getD (vs.getD j 0) 0#32).toNat % 256 = tagOf (.l lv) := htag
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← htag']; omega
  rw [htg] at hm3
  have hcxl := s.regs.rcx.toBitVec.isLt
  have hself : ∀ (m : Handle), lv = .param m → (y.x.img.us.getD (vs.getD j 0 + 2) 0#32 = BitVec.ofNat 32 (c.cv.lps.getD j 0) ↔ ownL y.σ.store (vs.getD j 0) (c.cv.lps.getD j 0)) := by
    intro m hm
    subst hm
    obtain ⟨hn, hu⟩ := hpar m rfl
    rw [show y.x.img.us.getD (vs.getD j 0 + 2) 0#32 = BitVec.ofNat 32 m from hu, ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hn hu32) hk32]
    unfold ownL
    rw [hlv]
    exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
  have hmark : ∀ q : MachineData, (¬ ownL y.σ.store (vs.getD j 0) (c.cv.lps.getD j 0)) → HdRegs W n y t a q → q.regs.rbx.toBitVec.toNat = c.cv.type →
      (ecuts L W K probeT n y R ra t v).pre (.rmark a nm us vs c o) q := fun q hn hq hb =>
    ⟨hq, hC, hb, ownLevels_no hlen hj hn⟩
  have hall' : (∀ i, i < j + 1 → ownL y.σ.store (vs.getD i 0) (c.cv.lps.getD i 0)) → vs.length ≤ j + 1 → OldWay W y a.args a.hd := fun h hl _ => by
    have ho : ownLevels y.σ.store vs c.cv.lps = true := (ownLevels_iff vs c.cv.lps hlen).2 fun i hi => h i (by omega)
    rw [hC.plain]
    refine rawHead_no3 hC.view hC.kept ?_
    rw [recTy_eq hC.find hC.lvls, ite_eq_right]
    rintro ⟨-, -, -, -, h0⟩
    rw [ho] at h0; exact Bool.noConfusion h0
  have hsame : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r12 = s.regs.r12 → q.regs.rdi = s.regs.rdi → q.regs.rsi = s.regs.rsi → q.regs.rdx = s.regs.rdx → q.regs.r13 = s.regs.r13 → HdRegs W n y t a q :=
    fun q b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 => hR.same W b1 b2 b3 Kept.intro b4 b5 b6 b7 b8 b9 b10
  have h1j : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
  clear hF1 hF2 hall hcell hnames hcnt hfitl hacc hrep hok henv hG hEw hBw htop' htopl husl4 hebl hewc hoffl ho6 hv3 hpar htag he1 he2
  change Satisfies (RawMem W y R ra t (a.g y) (y.σ.store.lbr y.a.i) freeW s) _ at hmem
  dsimp only [HA.g] at hmem hm1 hm2 hm3 hm4 ⊢
  obtain ⟨M, hM⟩ : ∃ M, M = RawMem W y R ra t ⟨a.args, a.nd, y.σ, y.x, a.φ⟩ (y.σ.store.lbr y.a.i) freeW s := ⟨_, rfl⟩
  rw [← hM] at hmem hm1 hm2 hm3 hm4 ⊢
  by_cases ht : tagOf (.l lv) = 20
  · have hlvp : ∃ m, lv = .param m := by
      cases lv with
      | param m => exact ⟨m, rfl⟩
      | _ => simp [tagOf] at ht
    obtain ⟨m0, rfl⟩ := hlvp
    have hs := hself m0 rfl
    rw [show BitVec.ofNat 8 (tagOf (.l (NodeL.param m0))) = 20#8 from rfl] at hm3
    clear hself htg
    xrun hk
    ·
      rename_i hne
      xcut (.rmark a nm us vs c o)
      case pre => exact hmark _ (fun h => (beq_eq_false_iff_ne.1 hne) (hs.2 h)) (hsame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hbx
      case mem => exact hM ▸ hm
      case meas => show 1 < vs.length - j + 4; omega
    ·
      rename_i heq hc
      have hc' : j + 1 < vs.length := by
        have := ult_tE hc
        rw [h1j, h9] at this; exact this
      xcut (.ridl a nm us vs c o (j + 1))
      case pre =>
        refine ⟨hsame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hC, hbx, hc', h1j, h9, h10, h11, fun i hi => ?_⟩
        by_cases hij : i < j
        · exact hown i hij
        · obtain rfl : i = j := by omega
          exact hs.1 heq
      case mem => exact hM ▸ hm
      case meas => show vs.length - (j + 1) + 4 < vs.length - j + 4; omega
    ·
      rename_i heq hc
      have hc' : vs.length ≤ j + 1 := by
        have := ult_fE hc
        rw [h1j, h9] at this; exact this
      xcut (.hc a)
      case pre =>
        refine ⟨hsame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hall' (fun i hi => ?_) hc'⟩
        by_cases hij : i < j
        · exact hown i hij
        · obtain rfl : i = j := by omega
          exact hs.1 heq
      case mem => exact hM ▸ hm
      case meas => show 3 < vs.length - j + 4; omega
  ·
    have hn : ¬ ownL y.σ.store (vs.getD j 0) (c.cv.lps.getD j 0) := fun h => by
      unfold ownL at h
      rw [hlv] at h
      cases h
      exact ht rfl
    have h8 : (BitVec.ofNat 8 (tagOf (.l lv)) == 20#8) = false := by
      cases lv <;> first | rfl | exact absurd rfl ht
    xstep 4
    all_goals first
      | (rename_i hq; rw [hq] at h8; exact absurd h8 (by decide))
      | (xcut (.rmark a nm us vs c o)
         case pre => exact hmark _ hn (hsame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hbx
         case mem => exact hM ▸ hm
         case meas => show 1 < vs.length - j + 4; omega)

/-- The mark stays in the constant's node: the geometry and the pads. -/
theorem markX_geo {W : KView} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} (hd : Handle) :
    KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x (markX W x hd) :=
  ⟨⟨List.length_set .., Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, W.tGeom_refl _, rfl, rfl, (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptGeom_refl _⟩

theorem markX_pads {W : KView} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {st : Store} {hd nm us : Handle} (hv : st.viewE? hd = some (.const nm us)) :
    ConLecheX86.F2.Prove.F7.KPadsKept st st x.img (markX W x hd).img := by
  refine ConLecheX86.F2.Prove.F7.KPadsKept.of_cover fun u hu => ?_
  obtain ⟨ent, hent, hnode⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have h1 := hu hd ent hent
  have hu8 : ent.node.units = 8 := by rw [hnode]; rfl
  rw [hu8] at h1
  have hne : (hd + 6 : Nat) ≠ u := fun h => h1 (h ▸ ⟨Nat.le_add_right hd 6, Nat.add_lt_add_left (by decide) hd⟩)
  show (x.img.us.set (hd + 6) 1#32).getD u 0 = x.img.us.getD u 0
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_rmark {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hCW : ConstWords W probeT)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (a : HA) (nm us : Handle)
    (vs : List Handle) (c : CInfoH) (o : Nat) :
    (ecuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.rmark a nm us vs c o) := by
  xenter hk
  obtain ⟨hR, hC, hbx, hown⟩ := hpre
  have hG := hR.geo
  obtain ⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := id hG
  obtain ⟨⟨f0, b0, hv0⟩, hfn, hargs, hlhd⟩ := hR.app
  simp only [RawMem, KCells_eq, freeW] at hmem ⊢
  dsimp only [HA.g] at hbp hsp hnd16 hnd hlargs hrep hgeo hext hφ hext_pk hacc hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, -, hd7, -, -, -, -, hhd32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok hC.view
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hwB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (a.nd - 4 * a.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hdi := hR.rdi
  have hdil : s.regs.rdi.toBitVec.toNat + 6 < y.x.img.us.length := by rw [hdi]; omega
  have hHW : WrOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 24#64) 4 := by
    rw [h15']; exact ((hacc.1.nodes hok).c3 (ConLecheX86.Prove.Store.viewE?_some.mp hC.view) hdi).1
  have hmk := hCW.mark hrep hC.view hC.res
  have hok1 := hmk.1
  have hrbx64 := hbx
  rw [← h15', ← h14']
  xrun hk
  xcut (.rl ⟨a.args, a.nd, { y.σ with constTy := y.σ.constTy.put a.hd 1 }, markX W y.x a.hd, a.φ⟩ a.hd)
  case pre =>
    have hG' : HdGeo W n y t ⟨a.args, a.nd, { y.σ with constTy := y.σ.constTy.put a.hd 1 }, markX W y.x a.hd, a.φ⟩ s :=
      { bp := hbp, sp := hsp, df := hdf, kept := hkept, r14 := h14, r15 := h15, r12 := h12,
        ent := ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, nd16 := hnd16, ndk := hnd, lim := hlim,
        live := hlargs, rep := hmk, geo := hgeo.trans (markX_geo a.hd), ext := hext, fuel := hφ, pads := markX_pads hC.view, acc := hacc.of_geom (markX_geo a.hd) }
    refine ⟨⟨HdGeo.loop W ?_ ?_ ?_, hC.full, hC.plain, ⟨nm, us, vs, c, hC.view, hC.lvls, hC.find, hC.len, hC.pos, hown⟩, ⟨hC.ovl, hC.cap⟩, ?_, ?_⟩, ?_⟩
    · exact hG'.same W rfl rfl rfl hkept rfl rfl rfl
    · exact Nat.zero_le _
    · show LiveE y.σ.store s.regs.rbx.toBitVec.toNat
      rw [hbx]; exact hC.tyl
    ·
      intro b hb
      have hle : LiveE y.σ.store y.a.i := by unfold LiveE; rw [hv0]; rfl
      have hcl := ConLecheX86.F2.Prove.UwL.clo_args hok.wf y.a.i [] _ hargs (ConLecheX86.F2.Prove.UwL.clo_of_lbr hok.wf hle hC.ecl) (fun _ h => nomatch h) b hb
      exact lbrCut_zero hcl.2
    · show y.σ.store.lbr s.regs.rbx.toBitVec.toNat ≤ 0
      rw [hbx, hC.cl]; exact Nat.zero_le _
    ·
      have hr : rawHeadH rawF.first false y.fe y.a.i a.hd a.args.length y.σ = .ok (some c.cv.type, y.σ) := by
        refine rawHead_yes hC.view hC.kept hC.ecl hC.cap hC.res (by rw [hC.ovl]; rfl) hC.cty ?_
        rw [recTy_eq hC.find hC.lvls, ite_eq_left ⟨by have := hC.pos; omega, hC.len, hC.lp, hC.cl, hown⟩]
      have hb := bodyR_raw (L2 := L) (F := rawF) (k := K y.fe n y.e) (d := y.a.d) hv0 hfn hargs hr (σ₁ := { y.σ with constTy := y.σ.constTy.put a.hd 1 }) rfl
      show bodyM L K n y.a y.fe y.e y.σ = spR L W K rawF n y a.hd s.regs.rbx.toBitVec.toNat
        (pend W ⟨a.args, a.nd, { y.σ with constTy := y.σ.constTy.put a.hd 1 }, markX W y.x a.hd, a.φ⟩ 0)
        (a.args.drop 0) { y.σ with constTy := y.σ.constTy.put a.hd 1 }
      have hbody : bodyM L K n y.a y.fe y.e y.σ = inferBodyRHF2 L rawF false (K y.fe n y.e) y.fe y.a.d y.a.i y.σ := by
        show (if y.a.f = true then inferBodyIOHF2 (K y.fe n y.e) y.fe y.a.d y.a.i
          else inferBodyRHF2 L rawF y.e (K y.fe n y.e) y.fe y.a.d y.a.i) y.σ = _
        rw [ite_eq_right (by rw [hC.full]; decide)]
        exact congrArg (fun e => inferBodyRHF2 L rawF e (K y.fe n y.e) y.fe y.a.d y.a.i y.σ) hC.plain
      rw [hbody, hb, hbx, List.drop_zero]
      simp only [pend, accOf_self]
      unfold spR; rw [hC.plain]
  case mem =>
    show SepProp.Satisfies (RawMem W y R ra t _ a.hd freeW _) m
    simp only [RawMem, KCells_eq, freeW]
    rw [← h15', ← h14', show KRest (KView.withEnv W) s.regs.r14.toBitVec s.regs.r15.toBitVec (markX W y.x a.hd) = KRest (KView.withEnv W) s.regs.r14.toBitVec s.regs.r15.toBitVec y.x from rfl]
    rw [hdi, show s.regs.rdi.toBitVec = BitVec.ofNat 64 a.hd from by rw [← hdi]; exact (ofNat_toNat64 _).symm] at hm
    xsep hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
