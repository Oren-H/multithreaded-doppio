import ConLecheX86.F2.Prove.UwL.RCMem
import ConLecheX86.F2.Prove.F5c.ILPTopCuts
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

variable [XHost] {W : KView} {E : Env}

/-! ## The model -/

section Model

variable {fe : EnvV} {σ : RState} {n e : Handle} {args : List Handle} {cv : CValH} {v : Handle} {hint : ReducibilityHint}

omit [XHost] in
theorem raw_yes (h1 : 1 ≤ args.length) (h2 : args.length ≤ 255) (hf : fe.base.findH σ.store n = some (.defnInfo cv v hint)) {ty b : Handle}
    (hv : σ.store.viewE? v = some (.lam ty b)) (hl : σ.store.hasLP v = true) (h3 : σ.store.lbr v = 0) (h4 : σ.store.lbr e = 0) :
    rawBodyH fe n e args σ = .ok (some (v, b), σ) := by
  unfold rawBodyH
  rw [ite_eq_right (by omega), runB (show linkC fe n σ = .ok (fe.base.findH σ.store n, σ) from rfl), hf]
  dsimp only
  rw [runB (show hasLPM v σ = .ok (σ.store.hasLP v, σ) from rfl), runB (show lbrM v σ = .ok (σ.store.lbr v, σ) from rfl),
    runB (show lbrM e σ = .ok (σ.store.lbr e, σ) from rfl), ite_eq_left ⟨hl, h3, h4⟩, runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  rfl

omit [XHost] in
/-- It may not: no lambda, no level names, a loose variable in it or in the side. -/
theorem raw_no (h1 : 1 ≤ args.length) (h2 : args.length ≤ 255) (hf : fe.base.findH σ.store n = some (.defnInfo cv v hint)) {w : NodeE}
    (hv : σ.store.viewE? v = some w) (h : ¬ ((∃ ty b, w = .lam ty b) ∧ σ.store.hasLP v = true ∧ σ.store.lbr v = 0 ∧ σ.store.lbr e = 0)) :
    rawBodyH fe n e args σ = .ok (none, σ) := by
  unfold rawBodyH
  rw [ite_eq_right (by omega), runB (show linkC fe n σ = .ok (fe.base.findH σ.store n, σ) from rfl), hf]
  dsimp only
  rw [runB (show hasLPM v σ = .ok (σ.store.hasLP v, σ) from rfl), runB (show lbrM v σ = .ok (σ.store.lbr v, σ) from rfl),
    runB (show lbrM e σ = .ok (σ.store.lbr e, σ) from rfl)]
  by_cases hc : σ.store.hasLP v = true ∧ σ.store.lbr v = 0 ∧ σ.store.lbr e = 0
  · rw [ite_eq_left hc, runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
    cases w with
    | lam ty b => exact absurd ⟨⟨ty, b, rfl⟩, hc⟩ h
    | _ => rfl
  · rw [ite_eq_right hc]; rfl

end Model

variable {x : KArgs (KView.withEnv W) HDL}

theorem noRaw_ofC {hd nm us : Handle} {args : List Handle} (h1 : Red.appArgsAccS x.σ.store x.a.i [] = some args) (h2 : Red.appFnS x.σ.store x.a.i = some hd)
    (h3 : x.σ.store.viewE? hd = some (.const nm us)) (h : constX E x args hd nm x.σ = copyX E x args hd x.σ) : NoRaw E x := by
  intro args' hd' nm' us' g1 g2 g3 _
  rw [h1] at g1; cases g1
  rw [h2] at g2; cases g2
  rw [h3] at g3; cases g3
  exact h

omit [XHost] in
/-- A side with an argument is an application. -/
theorem app_of_argsC {st : Store} {e : Handle} {args : List Handle} (hl : LiveE st e) (h : Red.appArgsAccS st e [] = some args) (h1 : 1 ≤ args.length) :
    ∃ f a, st.viewE? e = some (.app f a) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  by_cases hn : ∃ f a, v = .app f a
  · obtain ⟨f, a, rfl⟩ := hn; exact ⟨f, a, hv⟩
  · rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv (fun f a e => hn ⟨f, a, e⟩)] at h
    cases h; exact absurd h1 (by simp)

/-- A state with `rcx` written as the value it holds. -/
theorem wpS_rcx {rest : Program} {Q : MachineData → Prop} {F : Int64 → MachineData → Prop} {s : MachineData} {A : DataMem → Prop} {a : BitVec 64}
    (ha : s.regs.rcx.toBitVec = a) (h : wpS rest Q F { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } A) : wpS rest Q F s A := by
  have e : { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } = s := by rw [← ha, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

/-- **The way behind the counts' yes**: the state with the new number, the image with the new word. -/
theorem way_raw {hs : W.Stk} {t s s' : MachineData} {hd nm us v b : Handle} {args : List Handle} {cv : CValH} {hint : ReducibilityHint} {n : Nat}
    (hE : Ent E x t) (hw : Way E x t (g0 x x.φ) (start E x) s) (hL : Laws W E) (hargs : Red.appArgsAccS x.σ.store x.a.i [] = some args)
    (hfn : Red.appFnS x.σ.store x.a.i = some hd) (hcst : x.σ.store.viewE? hd = some (.const nm us))
    (hfv : x.fe.findV x.σ.store nm = some (.defnInfo cv v hint)) (hlen : x.σ.store.lsLen? us = some cv.lps.length) (hprobe : probeConstVal hd x.σ = .ok (none, x.σ))
    (hraw : rawBodyH x.fe nm x.a.i args x.σ = .ok (some (v, b), x.σ)) (ha : askRawM hd x.σ = .ok (true, cntPut x.σ hd n))
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) :
    Way E x t ⟨cntPut x.σ hd n, hs.setWords x.x ((hs.words x.x).set (cntIx hd) (cntW hd n)), x.φ⟩ (goX E x x.a.lim v args (some hd) b) s' := by
  have hrep := hs.krep_setWords (ws := (hs.words x.x).set (cntIx hd) (cntW hd n)) hE.rep (List.length_set ..)
  have e : ({ x.σ with hm := { x.σ.hm with counts := (hs.words x.x).set (cntIx hd) (cntW hd n) } } : RState) = cntPut x.σ hd n := by
    rw [cntPut, (hs.krep_words hE.rep).1]
  rw [e] at hrep
  exact
    { step := (lim_start hfn hcst hfv hlen hargs).trans (const_raw hprobe hraw ((congrFun (hL.ask _ _ _ _) _).trans ha))
      rep := hrep
      geo := ⟨Geom.refl _, W.tGeom_refl _, rfl, rfl, hs.geomC_set (List.length_set ..)⟩
      ext := Store.Ext.refl _
      fuel := Nat.le_refl _
      pads := fun _ _ _ => rfl
      r14 := h14.trans hw.r14
      r15 := h15.trans hw.r15
      df := hdf.trans hw.df }

set_option maxHeartbeats 4000000 in
theorem r_wraw {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (_hC : Callees W E nc nd nm) (hs : W.Stk) (hd nm' : Handle)
    (args : List Handle) : Reg W E (.wraw hd nm' args) := by
  intro x R ra t hE hU
  xenter hk
  obtain ⟨hw, ⟨hsp, hbx⟩, h10, hdx, hbp, hdi, h12, h9, hl1, hl2, hargs, hfn, ⟨us, hcst⟩, hdcl, hprobe⟩ := hpre
  have h15 := hw.rB hE
  have h14 := hw.rS hE
  have hrd : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hw.rdB hE
  have hrep := hE.rep
  have hacc := hE.kacc
  have hok := hrep.1
  have hlive : LiveE x.σ.store x.a.i := hE.args.1.2.2.1.2.2.2
  obtain ⟨hdU, nmU, usU, cv, val, hint, hfnU, hcstU, hfvU, hlenU⟩ := ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_facts hU
  rw [hfn] at hfnU; cases hfnU
  rw [hcst] at hcstU; cases hcstU
  have happ := app_of_argsC hlive hargs hl1
  obtain ⟨⟨vN, hvN⟩, -, hn32, -, hpk⟩ := viewE_const2 hok hcst
  have hn4 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have henv : ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.rep
  have hd32 : hd < 2 ^ 32 := (live_facts2 hok hcst).2.2.2.2
  have hdl4 : s.regs.rdi.toBitVec.toNat + 4 < x.x.img.us.length := by omega
  obtain ⟨c0, hfc, hfv, hcr⟩ := (link_found henv hvN).2 (by
    rw [← ConLecheX86.F2.Prove.Env.nw_toNat]; exact fun h => hdcl ((henv.word _ vN hvN).1.mpr h))
  rw [hfvU] at hfv; cases hfv
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp (show LiveE x.σ.store val from
    ConLecheX86.Prove.F7.liveE_of_decodeE (hrep.2.2.1.decs.val hfvU rfl))
  obtain ⟨htb, -, -, hendb, hb32⟩ := live_facts2 hok hvx
  have hup := Node.units_pos (Node.e vx)
  obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.mp hlive
  have heu : s.regs.rbx.toBitVec.toNat < x.x.img.us.length := by
    obtain ⟨-, -, -, h1, -⟩ := live_facts2 hok hve
    have := Node.units_pos (Node.e ve); omega
  have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega
  have hrdE : RdOK x.x.env.eb (8 * x.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  obtain ⟨ob, hobe, hob⟩ : ∃ ob : BitVec 64, BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32) = ob ∧
      ob.toNat = (x.x.img.us.getD (nm' + 4) 0#32).toNat := by
    refine ⟨_, rfl, ?_⟩
    rw [hdi, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  obtain ⟨-, -, -, -, hidx2, h8o, ho6⟩ := rec_idx hob hcr.1 henv.et_le henv.ews_cap
  have hgeo := henv.eb_geom.2
  have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat = val := by
    rw [hob, ConLecheX86.Prove.F7.UnfoldDef.hi32_fld]; exact hcr.2.2.2.2.2.1
  have hxl : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat < x.x.img.us.length := by rw [hval]; omega
  obtain ⟨hcw, hlen⟩ := hs.krep_words hrep
  have hi : cntIx hd < (hs.words x.x).length := by rw [hlen]; exact Nat.mod_lt _ (by decide)
  have hacw := hs.accC hacc.2.2.2.2
  obtain ⟨A, hA⟩ : ∃ A, x.S + BitVec.ofNat 64 (8 * cntIx hd) = A := ⟨_, rfl⟩
  obtain ⟨hla, hha⟩ := cnt_addr hA
  have hw1 : WrOK (A + 2785280#64) 4 := by rw [← hla]; exact hacw.sub _ _ (by change cntIx hd < (hs.cnt x.x.kept).length at hi; omega)
  have hw2 : WrOK (A + 2785284#64) 4 := by
    rw [← hha, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
    exact hacw.sub _ _ (by change cntIx hd < (hs.cnt x.x.kept).length at hi; omega)
  simp only [g0] at hw ⊢
  rw [memW_open x R ra t hs _ args _ hi hA, ← h15, ← h14]
  dsimp only
  clear hendb hup hacw
  xstep 2
  rw [hobe]
  xstep 14
  ·
    rename_i h6
    rw [hval] at h6
    have hn := ConLecheX86.Prove.F7.WhnfCore.notlam_of_tag fun e => absurd ((tag8_iff htb (by decide)).mpr e) (by simpa using h6)
    xcut .wback
    · exact ⟨hw.nextC rfl rfl rfl rfl, ⟨hsp, hbx⟩, h10, noRaw_ofC hargs hfn hcst (const_copy hprobe (raw_no hl1 hl2 hfc hvx fun h => h.1.elim fun ty h => h.elim fun b h => hn ty b h)), happ⟩
    · show m ⊨ MemW x R ra t (g0 x x.φ) [] s.regs.rsp.toBitVec
      refine Satisfies.mono (memW_back x R ra t _ args _ (by omega)) ?_
      rw [memW_open x R ra t hs _ args _ hi hA, ← h15, ← h14]
      exact hm
  ·
    rename_i h6 af hz
    rw [hval] at hz
    have h0 : x.σ.store.hasLP val = false := by
      have := ConLecheX86.F2.Prove.F5c.ILPTop.lp_bit hok (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hvx)
      rw [hz] at this; simpa using this.symm
    xcut .wback
    · exact ⟨hw.nextC rfl rfl rfl rfl, ⟨hsp, hbx⟩, h10, noRaw_ofC hargs hfn hcst (const_copy hprobe (raw_no hl1 hl2 hfc hvx fun h => absurd h.2.1 (by simp [h0]))), happ⟩
    · show m ⊨ MemW x R ra t (g0 x x.φ) [] s.regs.rsp.toBitVec
      refine Satisfies.mono (memW_back x R ra t _ args _ (by omega)) ?_
      rw [memW_open x R ra t hs _ args _ hi hA, ← h15, ← h14]
      exact hm
  ·
    rename_i h6 af hz hr
    rw [hval] at hr
    have h0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hvx hr
    xcut .wback
    · exact ⟨hw.nextC rfl rfl rfl rfl, ⟨hsp, hbx⟩, h10, noRaw_ofC hargs hfn hcst (const_copy hprobe (raw_no hl1 hl2 hfc hvx fun h => h0 h.2.2.1)), happ⟩
    · show m ⊨ MemW x R ra t (g0 x x.φ) [] s.regs.rsp.toBitVec
      refine Satisfies.mono (memW_back x R ra t _ args _ (by omega)) ?_
      rw [memW_open x R ra t hs _ args _ hi hA, ← h15, ← h14]
      exact hm
  ·
    rename_i h6 af hz hr hr2
    rw [hbx] at hr2
    have h0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hve hr2
    xcut .wback
    · exact ⟨hw.nextC rfl rfl rfl rfl, ⟨hsp, hbx⟩, h10, noRaw_ofC hargs hfn hcst (const_copy hprobe (raw_no hl1 hl2 hfc hvx fun h => h0 h.2.2.2)), happ⟩
    · show m ⊨ MemW x R ra t (g0 x x.φ) [] s.regs.rsp.toBitVec
      refine Satisfies.mono (memW_back x R ra t _ args _ (by omega)) ?_
      rw [memW_open x R ra t hs _ args _ hi hA, ← h15, ← h14]
      exact hm
  ·
    have h6 : BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat 0#32) = 6#8 := by
      assumption
    have hz : (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat 0#32 &&& 512#32 == 0#32) = false := by
      assumption
    have hr : BitVec.setWidth 16 (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat 0#32 >>> 16) =
        0#16 := by assumption
    have hr2 : BitVec.setWidth 16 (x.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16) = 0#16 := by assumption
    rw [hval] at h6 hz hr
    rw [hbx] at hr2
    obtain ⟨ty, bb, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag ((tag8_iff htb (by decide)).mp h6)
    have hlp : x.σ.store.hasLP val = true := by
      have := ConLecheX86.F2.Prove.F5c.ILPTop.lp_bit hok (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hvx)
      rw [hz] at this; simpa using this.symm
    have hv0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hvx hr
    have he0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hve hr2
    have hraw := raw_yes (e := x.a.i) hl1 hl2 hfc hvx hlp hv0 he0
    have hdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = hd := by
      rw [BitVec.toNat_setWidth, hdx]; exact Nat.mod_eq_of_lt hd32
    xstep 1
    refine wpS_rcx (a := A) ?_ ?_
    · show s.regs.r14.toBitVec + ((s.regs.rdx.toBitVec * 18446744072069020081#64) >>> 13 &&& 65528#64) = _
      rw [cnt_place, h14, hdx]; exact hA
    have hdx' : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 hd := BitVec.eq_of_toNat_eq (hdx32.trans (Nat.mod_eq_of_lt hd32).symm)
    have hd32' : hd < 4294967296 := hd32
    clear hrdE hrdEb hidx2 ho6 hgeo hxl hz hr hr2 htb
    xrun hk
    ·
      rename_i hlo hhi
      rw [← hcw] at hlo hhi
      have ha : askRawM hd x.σ = .ok (false, x.σ) := by
        refine askRaw_copy (by rw [hlo]; exact hdx32) fun h3 => ?_
        rw [BitVec.ult] at hhi; exact absurd h3 (of_decide_eq_false hhi)
      xcut .wback
      · exact ⟨hw.nextC rfl rfl rfl rfl, ⟨hsp, hbx⟩, h10, noRaw_ofC hargs hfn hcst (const_copy' hprobe hraw ((congrFun (hL.ask _ _ _ _) _).trans ha)), happ⟩
      · show m ⊨ MemW x R ra t (g0 x x.φ) [] s.regs.rsp.toBitVec
        refine Satisfies.mono (memW_back x R ra t _ args _ (by omega)) ?_
        rw [memW_open x R ra t hs _ args _ hi hA, ← h15, ← h14]
        exact hm
    ·
      rename_i hlo hhi
      rw [← hcw] at hlo hhi
      have h3 : ((x.σ.hm.counts.getD (cntIx hd) 0#64).extractLsb' 32 32).toNat < 3 := by
        rw [BitVec.ult] at hhi; exact of_decide_eq_true hhi
      have ha := askRaw_more (σ := x.σ) (c := hd) (by rw [hlo]; exact hdx32) h3
      xcut (.wgo ⟨cntPut x.σ hd (((x.σ.hm.counts.getD (cntIx hd) 0#64).extractLsb' 32 32).toNat + 1), hs.setWords x.x ((hs.words x.x).set (cntIx hd)
        (cntW hd (((x.σ.hm.counts.getD (cntIx hd) 0#64).extractLsb' 32 32).toNat + 1))), x.φ⟩ hd val bb args)
      · exact ⟨way_raw hE hw hL hargs hfn hcst hfvU hlenU hprobe hraw ha rfl rfl rfl, ⟨hsp, hbx⟩, h10, hdx, hval, h12, h9, hl1, hl2, rfl, hargs, hfn, ⟨ty, hvx⟩,
          he0, hv0, nm', us, cv, hint, hcst, hfc, hfvU, hlenU⟩
      · show m ⊨ MemW x R ra t _ args s.regs.rsp.toBitVec
        rw [memW_close x R ra t hs _ x.x _ args _ hi hA, ← h15, ← h14, cntW_lo hd32' (by omega), cntW_hi hd32' (by omega), BitVec.ofNat_add, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, ← hdx', ← hlo, hcw]
        refine Satisfies.mono ?_ hm
        xent
    ·
      rename_i hlo
      rw [← hcw] at hlo
      have ha : askRawM hd x.σ = .ok (true, cntPut x.σ hd 1) :=
        askRaw_new fun e => beq_eq_false_iff_ne.mp hlo (BitVec.eq_of_toNat_eq (e.trans hdx32.symm))
      xcut (.wgo ⟨cntPut x.σ hd 1, hs.setWords x.x ((hs.words x.x).set (cntIx hd) (cntW hd 1)), x.φ⟩ hd val bb args)
      · exact ⟨way_raw hE hw hL hargs hfn hcst hfvU hlenU hprobe hraw ha rfl rfl rfl, ⟨hsp, hbx⟩, h10, hdx, hval, h12, h9, hl1, hl2, rfl, hargs, hfn, ⟨ty, hvx⟩,
          he0, hv0, nm', us, cv, hint, hcst, hfc, hfvU, hlenU⟩
      · show m ⊨ MemW x R ra t _ args s.regs.rsp.toBitVec
        rw [memW_close x R ra t hs _ x.x _ args _ hi hA, ← h15, ← h14, cntW_lo hd32' (by decide), cntW_hi hd32' (by decide), ← hdx']
        refine Satisfies.mono ?_ hm
        xent

end

end ConLecheX86.F2.Prove.UwL
