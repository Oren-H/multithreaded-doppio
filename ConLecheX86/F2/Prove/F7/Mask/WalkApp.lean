import ConLecheX86.F2.Prove.F7.Mask.WalkAppM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

attribute [local xside] rdA rdAhi rdAlo wrA

section Regions

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- A step is paid; the head's kind decides. -/
theorem r_disp (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.disp g w h E L p) := by
  xenter hk
  obtain ⟨hP, hH, hD⟩ := hpre
  have hok := hP.rep.1
  have hB := hP.units
  have hcp : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hbx := hH.rbx
  obtain ⟨u, hv⟩ := Option.isSome_iff_exists.mp hH.live
  have hsp := (live_facts2 hok hv).2.2.2.1
  have h4 : AtW x.a.A (s.regs.rbp.toBitVec + 16#64) 2 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
  have a1 := h4.rd (n := 8) hP.rd (by decide)
  have a2 := h4.wr (n := 8) hP.wr (by decide)
  have b1 : 2 < g.ws.length := by rw [hP.len]; decide
  simp only [Cut.mem]
  rw [memF_split, ← hP.r15]
  have hs := hH.area.steps.1
  have hst := hH.area.steps.2
  have hm1 : maskSteps = 1024 := rfl
  have hi0 : s.regs.rbx.toBitVec.toNat < g.xi.img.us.length := by rw [hbx]; exact node_lt hok hv
  xstep 3
  ·
    rename_i hc
    have h0 : w.steps = 0 := by
      rw [hs] at hc; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hc; omega
    xcut (.no { g with ws := g.ws.set 2 (g.ws.getD 2 0#64 - 1#64) } w)
    · refine ⟨(hP.same).store (List.length_set ..), ?_, ?_⟩
      · show (g.ws.set 2 _).getD 3 0#64 ≠ 0#64 ↔ _
        rw [getD_set_ne _ (by decide)]; exact hH.toWalkS.word3
      · unfold DispIs at hD; rw [h0, disp_zero] at hD; exact hD
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15]; xsep hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  rename_i hc
  obtain ⟨n, hn⟩ : ∃ n, w.steps = n + 1 := by
    refine ⟨w.steps - 1, ?_⟩
    rw [hs] at hc; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc; omega
  have hy : g.ws.getD 2 0#64 - 1#64 = BitVec.ofNat 64 n := by
    rw [hs, hn]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hS : StepIs x lv { g with ws := g.ws.set 2 (g.ws.getD 2 0#64 - 1#64) } { w with steps := n } (maskStepF2 x.fe h E L p { w with steps := n }) := by
    unfold DispIs at hD; rw [disp_turn hn] at hD; exact hD
  have hH' := hH.pay (s' := s) hn hy
  have hP' := (hP.same (s' := s)).store (ws' := g.ws.set 2 (g.ws.getD 2 0#64 - 1#64)) (List.length_set ..)
  have hT : ∀ {c : BitVec 32}, BitVec.setWidth 32 (BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = c → tagOf (.e u) = c.toNat :=
    fun hz => ReduceNat.tag32_eq hok.arena hv (by rw [← hbx]; exact hz)
  have hN : ∀ {c : BitVec 32}, (BitVec.setWidth 32 (BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) == c) = false → tagOf (.e u) ≠ c.toNat :=
    fun hz => ReduceNat.tag32_ne hok.arena hv (by rw [← hbx]; exact hz)
  clear hs hc hy hD
  obtain ⟨g', hg⟩ : ∃ g', g' = { g with ws := g.ws.set 2 (g.ws.getD 2 0#64 - 1#64) } := ⟨_, rfl⟩
  have hgw : g.ws.set 2 (g.ws.getD 2 0#64 - 1#64) = g'.ws := by rw [hg]
  have hgx : g.xi = g'.xi := by rw [hg]
  have hgp : g.φ = g'.φ := by rw [hg]
  have hgs : g.σ = g'.σ := by rw [hg]
  rw [← hg] at hS hH' hP'
  rw [hgs] at hv
  xrun hk
  ·
    rename_i hz
    obtain ⟨f, a, rfl⟩ := kind5 (hT hz)
    xcut (.app g' { w with steps := n } h E L p f a)
    · exact ⟨hP'.same, hH'.regs, hv, hS⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show n * 2 ^ 40 + 2 ^ 38 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  ·
    rename_i hz
    obtain ⟨c, us, rfl⟩ := kind4 (hT hz)
    xcut (.const g' { w with steps := n } h L p c us)
    · exact ⟨hP'.same, hH'.bare.regs, hv, hS.congr (turn_const hv)⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show n * 2 ^ 40 + 2 ^ 38 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  ·
    rename_i hz
    obtain ⟨ty, b, rfl⟩ := kind6 (hT hz)
    xcut (.lam g' { w with steps := n } h E L p ty b)
    · exact ⟨hP'.same, hH'.regs, hv, hS⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show n * 2 ^ 40 + 2 ^ 38 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  ·
    rename_i hz
    obtain ⟨i, rfl⟩ := kind1 (hT hz)
    xcut (.bvar g' { w with steps := n } h E L p i)
    · exact ⟨hP'.same, hH'.regs, hv, hS⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show n * 2 ^ 40 + 2 ^ 38 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  ·
    rename_i hz
    obtain ⟨sn, i, e, rfl⟩ := kind11 (hT hz)
    xcut (.proj g' { w with steps := n } h E L p sn i e)
    · exact ⟨hP'.same, hH'.regs, hv, hS⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show n * 2 ^ 40 + 2 ^ 38 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  ·
    rename_i hz
    obtain ⟨i, ty, rfl⟩ := kind2 (hT hz)
    xcut (.stuck g' { w with steps := n } h L p)
    · exact ⟨hP'.same, hH'.bare.regs, hS.congr (turn_fvar hv)⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show n * 2 ^ 40 + 2 ^ 30 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  ·
    rename_i hz
    obtain ⟨ty, v, b, rfl⟩ := kind8 (hT hz)
    xcut (.no g' { w with steps := n })
    · exact ⟨hP'.same, hH'.toWalkS.word3, hS.to_no (turn_letE hv)⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 20
      omega
  ·
    rename_i h5 h4 h6 h1 h11 h2 hz
    xcut (.other g' { w with steps := n } h E L p)
    · exact ⟨hP'.same, hH'.regs, hS.congr (turn_rest hv (hN h5) (hN h4) (hN h6) (hN h1) (hN h11) (hN h2) (hN hz))⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15, ← hgw, ← hgx, ← hgp]; xsep hm
    · show n * 2 ^ 40 + 2 ^ 30 < w.steps * 2 ^ 40 + 2 ^ 20
      omega

set_option maxHeartbeats 4000000 in
/-- An application: its argument as it stands, a variable's word, or a node under the head's environment. -/
theorem r_app (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) (f a : Handle) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.app g w h E L p f a) := by
  xenter hk
  obtain ⟨hP, hH, hv, hS⟩ := hpre
  have hok := hP.rep.1
  obtain ⟨hu1, hu2, hsp, hlf, hla⟩ := app_node hok hv
  have hB := hP.units
  have hcp : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hbx := hH.rbx
  have hf32 := hP.lt32 _ hlf
  have ha32 := hP.lt32 _ hla
  have hzf : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hbx, hu1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32
  have hza : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := by
    rw [hbx, hu2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext ha32
  clear hu1 hu2
  have hi1 : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hbx]; exact hsp
  have hlb := lbr_app hok.wf hv
  have hlE := hH.lbr
  simp only [Cut.mem]
  rw [memF_split, ← hP.r15]
  xstep 4
  ·
    rename_i hr
    have hL : 31 ≤ L.length := by
      have h1 := hH.r13
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hr
      omega
    xcut (.no g w)
    · exact ⟨hP.same, hH.toWalkS.word3, hS.to_no (turn_app_full hv hL)⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15]; xsep hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 38
      omega
  rename_i hr
  have hL : L.length < 31 := by
    have h1 := hH.r13
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hr
    omega
  clear hr
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hla
  have hal := (Infer.Body.App.rng_lbr hok hu)
  obtain ⟨X, hX⟩ : ∃ X, X = BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) := ⟨_, rfl⟩
  rw [← hX] at hza ⊢
  have hua : a < g.xi.img.us.length := node_lt hok hu
  have hi2 : X.toNat < g.xi.img.us.length := by rw [hza]; exact hua
  have hXa : X = BitVec.ofNat 64 a := BitVec.eq_of_toNat_eq (by rw [hza, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have hF : ∀ {s' : MachineData}, s'.regs.r13 = s.regs.r13 → s'.regs.r12 = s.regs.r12 →
      s'.regs.rbx.toBitVec = BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32) → HeadS x lv g w f E L p s' :=
    fun h1 h2 h3 => ⟨hH.toArgS.regs h1, by rw [h3]; exact hzf, hlf, by omega, by rw [h2]; exact hH.env⟩
  xstep 4
  ·
    rename_i hz
    have h0 : g.σ.store.lbr a = 0 := Infer.Body.App.lbr_zero hok hu (by rw [← hza]; exact hz)
    xcut (.appput g w f E L p (.clo a [] false))
    · refine ⟨hP.same, hF rfl rfl rfl, hL, ?_, hS.to_disp (turn_app hv hL (arg_closed h0))⟩
      show VRep _ _ _ _ X _
      rw [hXa, ← cloW_closed]
      exact .node hla h0
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15]; xsep hm
    · show w.steps * 2 ^ 40 + 2 ^ 36 < w.steps * 2 ^ 40 + 2 ^ 38
      omega
  rename_i hz
  have h0 : g.σ.store.lbr a ≠ 0 := Infer.Body.App.lbr_ne_zero hok hu (by rw [← hza]; exact hz)
  clear hz
  xstep 2
  ·
    rename_i hz
    have hn := Infer.Body.App.tag1_not_bvar hok hu (by rw [← hza]; exact hz)
    xrun hk
    xcut (.appany g w f a E L p 0)
    · refine ⟨hP.same, hF rfl rfl rfl, hL, hla, by omega, by omega, hXa, ?_, ?_, ?_, hS.to_disp (turn_app hv hL (arg_node h0 hu hn))⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (g.xi.img.us.getD X.toNat 0#32 >>> 16)))).toNat = _
        rw [BitVec.toNat_setWidth, hza, hal]; omega
      · exact (BitVec.sub_zero _).symm
      · rw [List.take_zero]; exact openBit_of0
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15]; xsep hm
    · show w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr a - 0)) < w.steps * 2 ^ 40 + 2 ^ 38
      have := hH.env.len
      have := hH.area.nx.2
      have hc : maskEnvCap = 1787 := rfl
      omega
  ·
    rename_i hz
    obtain ⟨i, rfl⟩ := Infer.Body.App.tag1_bvar hok hu (by rw [← hza]; exact hz)
    clear hz
    have hcap := hH.area.nx.2
    obtain ⟨hw, hsa⟩ := bvar_node hok hu
    have hi := var_lt hok.wf hu (by omega) hH.env hcap
    obtain ⟨j, h2, hV⟩ := var_at (n := u64At g.xi.img.us (X.toNat + 2)) hH.env hi hcap (by rw [hza]; exact hw)
    have hE : E[i]? = some E[i] := List.getElem?_eq_getElem hi
    have a1 := h2.rd (n := 8) hP.rd (by decide)
    have b1 : j < g.ws.length := by rw [hP.len]; exact h2.lt
    have hi3 : X.toNat + 3 < g.xi.img.us.length := by rw [hza]; exact hsa
    clear hw hX hXa
    xrun hk
    xcut (.appput g w f E L p E[i])
    · exact ⟨hP.same, hF rfl rfl rfl, hL, hV, hS.to_disp (turn_app hv hL (arg_var h0 hu hE))⟩
    · simp only [Cut.mem]; rw [memF_split, ← hP.r15]; xsep hm
    · show w.steps * 2 ^ 40 + 2 ^ 36 < w.steps * 2 ^ 40 + 2 ^ 38
      omega

set_option maxHeartbeats 4000000 in
/-- One value of the environment more; behind the last one the node's word is put together. -/
theorem r_appany (g : St (KView.withEnv W)) (w : MW) (f a : Handle) (E L : List MV) (p : MF) (j : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.appany g w f a E L p j) := by
  xenter hk
  obtain ⟨hP, hH, hL, hla, hlE, hj, hax, hcx, hsi, hop, hD⟩ := hpre
  have hok := hP.rep.1
  have hcap := hH.area.nx.2
  have hM := hH.area.row.2.2
  have hc : maskEnvCap = 1787 := rfl
  have hjE : j < E.length := by omega
  obtain ⟨top, ha, ht, h5, h17, hV⟩ := hH.env.get hjE hcap
  have hbit := hV.bit hM (by omega) hP.lt32
  have h2 : AtW x.a.A (s.regs.rsi.toBitVec - 4#64) (top - 1 - j) 4 := by
    have h3 := (env_at ha (show j < top by omega) h17).2
    rwa [show s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * j + 4) = s.regs.rsi.toBitVec - 4#64 by
      rw [hsi]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at h3
  have a1 := h2.rd (n := 4) hP.rd (by decide)
  have b1 : top - 1 - j < g.ws.length := by rw [hP.len]; exact h2.lt
  have hop' : openBit (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec ||| BitVec.setWidth 32 (g.ws.getD (top - 1 - j) 0#64 >>> 32))) = anyOpen (E.take (j + 1)) := by
    rw [openBit_or, hop, hbit, anyOpen_take_succ hjE]
  simp only [Cut.mem, MemF]
  xrun hk
  ·
    rename_i hz
    have hj2 : j + 1 < g.σ.store.lbr a := by
      rcases Nat.lt_or_ge (j + 1) (g.σ.store.lbr a) with h1 | h1
      · exact h1
      · rw [show s.regs.rcx.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by rw [hcx]; show _ = 1; omega)] at hz
        exact absurd hz (by decide)
    xcut (.appany g w f a E L p (j + 1))
    · refine ⟨hP.same, hH.regs, hL, hla, hlE, hj2, hax, ?_, ?_, hop', hD⟩
      · show (s.regs.rcx.toBitVec - 1#64).toNat = _
        rw [BitVec.toNat_sub, hcx]; simp only [BitVec.toNat_ofNat]; omega
      · show s.regs.rsi.toBitVec - 8#64 = s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * (j + 1))
        rw [hsi]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · simp only [Cut.mem, MemF]; xsep hm
    · show w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr a - (j + 1))) < w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr a - j))
      omega
  ·
    rename_i hz _ _ _ _ _
    have hj2 : j + 1 = g.σ.store.lbr a := by
      rw [hz] at hcx; have : (1#64).toNat = 1 := rfl
      omega
    have ha32 := hP.lt32 _ hla
    have hen : ERep x.a.M g.σ.store g.ws top E := by
      rcases hH.env with h1 | ⟨top', h1, h2', h3⟩
      · rw [h1] at hjE; exact absurd hjE (Nat.not_lt_zero _)
      · have h4 := h3.1
        have h6 : top' = top := by
          have h7 := congrArg BitVec.toNat (h1.symm.trans ha)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h7
          omega
        rw [← h6]; exact h3
    have hwd := word_node (d := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec ||| BitVec.setWidth 32 (g.ws.getD (top - 1 - j) 0#64 >>> 32))) ha32 h17 ha
    rw [hop', hj2, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, ← hax, ← hP.rbp] at hwd
    xcut (.appput g w f E L p (.clo a E (anyOpen (E.take (g.σ.store.lbr a)))))
    · refine ⟨hP.same, hH.regs, hL, ?_, hD⟩
      show VRep _ _ _ _ (_ ||| _) _
      rw [hwd]
      exact .clo hla hlE hen.1 ht hen.2
    · simp only [Cut.mem, MemF]; xsep hm
    · show w.steps * 2 ^ 40 + 2 ^ 36 < w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr a - j))
      omega

set_option maxHeartbeats 4000000 in
/-- An argument's word goes into the frame. -/
theorem r_appput (g : St (KView.withEnv W)) (w : MW) (f : Handle) (E L : List MV) (p : MF) (v : MV) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.appput g w f E L p v) := by
  xenter hk
  obtain ⟨hP, hH, hL, hv, hD⟩ := hpre
  have h4 : AtW x.a.A (s.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
  have hf : AtW x.a.A (g.ws.getD 4 0#64 + s.regs.r13.toBitVec * 8#64) (frameAt lv + L.length) 0 := by
    have h1 := frame_at x.a.A hH.area.lv (show L.length < 32 by omega)
    have h2 : s.regs.r13.toBitVec * 8#64 = BitVec.ofNat 64 (8 * L.length) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hH.r13]; simp only [BitVec.toNat_ofNat]; omega
    rw [hH.toWalkS.frame, h2]; exact h1
  have a1 := h4.rd (n := 8) hP.rd (by decide)
  have a2 := hf.wr (n := 8) hP.wr (by decide)
  have b1 : 4 < g.ws.length := by rw [hP.len]; decide
  have b2 : frameAt lv + L.length < g.ws.length := by rw [hP.len]; exact hf.lt
  simp only [Cut.mem, MemF]
  xrun hk
  xcut (.disp { g with ws := g.ws.set (frameAt lv + L.length) s.regs.rax.toBitVec } w f E (v :: L) p)
  · exact ⟨(hP.same).store (List.length_set ..), hH.put hL hv, hD.words _⟩
  · simp only [Cut.mem, MemF]; xsep hm
  · show w.steps * 2 ^ 40 + 2 ^ 20 < w.steps * 2 ^ 40 + 2 ^ 36
    omega

set_option maxHeartbeats 4000000 in
/-- A variable at the head gives way to its value. -/
theorem r_bvar (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) (i : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.bvar g w h E L p i) := by
  xenter hk
  obtain ⟨hP, hH, hv, hS⟩ := hpre
  have hok := hP.rep.1
  obtain ⟨hw, hsp⟩ := bvar_node hok hv
  have hB := hP.units
  have hcp : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hbx := hH.rbx
  have hcap := hH.area.nx.2
  have hM := hH.area.row.2.2
  have hc : maskEnvCap = 1787 := rfl
  have hi := var_lt hok.wf hv hH.lbr hH.env hcap
  obtain ⟨j, h2, hV⟩ := var_at (n := u64At g.xi.img.us (s.regs.rbx.toBitVec.toNat + 2)) hH.env hi hcap (by rw [hbx]; exact hw)
  have hE : E[i]? = some E[i] := List.getElem?_eq_getElem hi
  obtain ⟨v, hvE⟩ : ∃ v, v = E[i] := ⟨_, rfl⟩
  rw [← hvE] at hE hV
  have a1 := h2.rd (n := 8) hP.rd (by decide)
  have b1 : j < g.ws.length := by rw [hP.len]; exact h2.lt
  have hi1 : s.regs.rbx.toBitVec.toNat + 3 < g.xi.img.us.length := by rw [hbx]; exact hsp
  have hlo := hV.lo hM (by omega) hP.lt32
  clear hw hvE
  simp only [Cut.mem]
  rw [memF_split, ← hP.r15]
  xrun hk
  ·
    rename_i hz
    have h0 : loOf v = 0 := by
      rw [← hlo]
      have h1 := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
      omega
    cases v with
    | clo t' V' o =>
      have h1 := (hV.clo_inv).1
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h1
      have h3 := (ConLecheX86.F2.Prove.F5.Spine.live_facts hok hu).2.2.1
      rw [show t' = 0 from h0] at h3
      exact absurd h3 (by decide)
    | hole j' =>
      xcut (.no g w)
      · exact ⟨hP.same, hH.toWalkS.word3, hS.to_no (turn_var_hole hv hE)⟩
      · simp only [Cut.mem]; rw [memF_split, ← hP.r15]; xsep hm
      · show 2 < w.steps * 2 ^ 40 + 2 ^ 38
        omega
  ·
    have hz := ‹(_ == (0#32 : BitVec 32)) = false›
    cases v with
    | hole j' =>
      exfalso
      rw [(hV.hole_inv).2] at hz
      rw [holeW_lo j' (by have := hV.hole_inv.1; omega)] at hz
      exact absurd hz (by decide)
    | clo t' V' o =>
      obtain ⟨hl, hr, top, hx, ht, hen⟩ := hV.clo_inv
      have ht32 := hP.lt32 _ hl
      have he := cloW_env (o := o) ht32 (show top < 2048 by omega)
      rw [← hx] at he
      have hlo' : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.ws.getD j 0#64))).toNat = t' := by
        rw [BitVec.toNat_setWidth, hlo]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
      xcut (.disp g w t' V' L p)
      · refine ⟨hP.same, ⟨hH.toArgS.regs, hlo', hl, hr, ?_⟩, hS.to_disp (turn_var hv hE)⟩
        rcases hen with ⟨h1, -, -⟩ | h1
        · exact .inl h1
        · refine .inr ⟨top, ?_, ht, h1⟩
          rw [← hP.rbp]
          refine congrArg (s.regs.rbp.toBitVec + ·) (BitVec.eq_of_toNat_eq ?_)
          rw [BitVec.toNat_setWidth, he, BitVec.toNat_ofNat]
      · simp only [Cut.mem]; rw [memF_split, ← hP.r15]; xsep hm
      · show w.steps * 2 ^ 40 + 2 ^ 20 < w.steps * 2 ^ 40 + 2 ^ 38
        omega

end Regions

end ConLecheX86.F2.Prove.F7.Mask
