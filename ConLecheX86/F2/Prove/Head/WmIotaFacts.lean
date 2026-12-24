import ConLecheX86.F2.Prove.Head.WmIotaCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

/-! ## Numbers -/

/-- A bit of a loaded word, as `testl` reads it. -/
theorem bit_test {w : BitVec 64} {k : Nat} (hk : k < 32) {v : Bool} (hv : BitIs w k v) :
    BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 0 32) &&& BitVec.ofNat 32 (2 ^ k) = 0#32 ↔ v = false := by
  have hb : w.toNat.testBit k = v := by
    have h1 : w.toNat / 2 ^ k % 2 = v.toNat := hv
    rw [Nat.testBit_eq_decide_div_mod_eq, h1]
    cases v <;> rfl
  have hl : ∀ i, (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 0 32) &&& BitVec.ofNat 32 (2 ^ k)).getLsbD i = (decide (i = k) && v) := by
    intro i
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
      have e1 : (ConLecheX86.Prove.Store.fld w 0 32).testBit i = w.toNat.testBit i := by
        show (w.toNat / 2 ^ 0 % 2 ^ 32).testBit i = _
        rw [Nat.pow_zero, Nat.div_one, Nat.testBit_mod_two_pow]; simp [hi]
      rw [e1, Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik; simp [hi, hb]
      · have : ¬ k = i := fun h => hik h.symm
        simp [hik, this]
    · rw [BitVec.getLsbD_of_ge _ _ (by lia)]
      have : i ≠ k := by lia
      simp [this]
  constructor
  · intro h
    have := hl k
    rw [h] at this
    simpa using this.symm
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [hl i]; simp

/-- `leal`-free sum of two loaded 32-bit numbers. -/
theorem sum32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 a) + BitVec.setWidth 64 (BitVec.ofNat 32 b)).toNat = a + b := by
  rw [BitVec.toNat_add, zx32 ha, zx32 hb]; lia

/-- An address `base + 8 * f`, `f` a loaded offset. -/
theorem off_addr {base : BitVec 64} {f : Nat} (hf : f < 2 ^ 32) :
    base + BitVec.setWidth 64 (BitVec.ofNat 32 f) * 8#64 = base + BitVec.ofNat 64 (8 * f) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, zx32 hf]
  simp only [BitVec.toNat_ofNat]
  lia

/-- `leaq (%rbp,%rsi,8), %rsi` behind the load of the rules' offset. -/
theorem rule_addr {base : BitVec 64} {q : Nat} (hq : q < 2 ^ 32) :
    base + BitVec.setWidth 64 (BitVec.ofNat 32 q) * 8#64 = base + BitVec.ofNat 64 (8 * (q + 2 * 0)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, zx32 hq]
  simp only [BitVec.toNat_ofNat]
  lia

theorem link_addr {base : BitVec 64} {u : BitVec 32} {q : Nat} (h : u.toNat = q) : base + BitVec.setWidth 64 u * 8#64 = base + BitVec.ofNat 64 (8 * q) := by
  subst h
  have h1 := off_addr (base := base) u.isLt
  rw [← h1]
  congr 3
  exact (BitVec.ofNat_toNat 32 u).symm ▸ (by simp)

/-- Two rules or more: `cmpl $2` does not jump. -/
theorem two_of_cmp {c : Nat} (hc : c < 2 ^ 32) (h : BitVec.ult (BitVec.ofNat 32 c) 2#32 = false) : 2 ≤ c := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h
  lia

/-- A level list's length word is zero. -/
theorem lvl_eq0' {u : BitVec 32} {L : Nat} (hw : u = BitVec.ofNat 32 L) (hL : L < 2 ^ 32) (h : u = 0#32) : L = 0 := by
  rw [hw] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  lia

/-- The spine of a live node has a length, at least what is counted already. -/
theorem numArgs_total {st : Store} (hwf : st.WF) : ∀ (h n : Nat), LiveE st h → ∃ m, Red.numArgsS st h n = some m ∧ n ≤ m := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    by_cases ha : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := ha
      obtain ⟨hf, -, hfl, -⟩ := F5.Spine.app_kids hwf hv
      obtain ⟨m, hm, hle⟩ := ih f hf (n + 1) hfl
      exact ⟨m, by rw [F5.Spine.numArgsS_app hv hf]; exact hm, by lia⟩
    · exact ⟨n, F5.Spine.numArgsS_other hv (fun f a h => ha ⟨f, a, h⟩) n, Nat.le_refl _⟩

/-- What is counted on the way down a spine is below `2 ^ 32`. -/
theorem numArgs_bound {st : Store} (hwf : st.WF) {m h i : Nat} (hl : LiveE st h) (hna : Red.numArgsS st m 0 = Red.numArgsS st h i) (hm : m < 2 ^ 32) :
    i < 2 ^ 32 := by
  obtain ⟨q, hq, hle⟩ := numArgs_total hwf h i hl
  have := numArgs_le (hna.trans hq)
  lia

theorem meas_step {a h f : Nat} (hf : f < h) : a + f < a + h := by lia

/-! ## A name's link and the head of a term -/

/-- A name node's link word lies in the arena, and is its unit `h + 4`. -/
theorem link_unit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeN} (hn : st.node? h = some (.n v)) :
    (h : Nat) + 5 < img.us.length ∧ (img.us.getD (h + 4) 0#32).toNat = ConLecheX86.F2.Prove.Env.nw img.us h := by
  have h1 := name_word_lt_top2 hok.wf2 hn
  have h2 := hok.wf.top_le
  have h3 := hok.arena.len
  refine ⟨by simp only [Handle] at *; lia, ?_⟩
  unfold ConLecheX86.F2.Prove.Env.nw
  exact (fld_u64At_loU img.us (h + 4)).symm

/-- **A name with a link stands in the environment's own table**, its record at the link's word. -/
theorem findH_P {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {n : Handle} {v : NodeN} (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (hn : st.node? n = some (.n v)) (hw : ConLecheX86.F2.Prove.Env.nw img.us n ≠ 0) :
    ∃ c, V.base.findH st n = some c ∧ V.findV st n = some c ∧ CRecOK e.ews e.et (ConLecheX86.F2.Prove.Env.nw img.us n) c := by
  obtain ⟨c, hc, hrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hr hn hw
  refine ⟨c, ?_, hc, hrec⟩
  obtain ⟨hiff, hk⟩ := hr.word n v hn
  have hd : st.declOf n ≠ 0 := fun h => hw (hiff.mp h)
  have hovl : V.ovl.find? (fun c => c.cv.name == n) = none := by
    apply ConLecheX86.Prove.Env.find?_none_of_rev
    intro j c' hc'
    have hjn := ConLecheX86.F2.Prove.Env.ovl_idx_lt hr hc'
    have hname := ConLecheX86.F2.Prove.Env.ovl_name hr hc'
    have hfr := (hr.fresh j hjn).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  unfold EnvV.findV at hc
  rw [hovl] at hc
  exact hc

section Head

variable {fe : EnvV} {σ : RState} {m h cj usj : Handle}

/-- A constructor's record behind the link of the head's name. -/
theorem HC.of_link {cvj : CValH} {nP nF : Nat} {ind : Handle} (hfn : Red.appFnS σ.store m = some h) (hv : σ.store.viewE? h = some (.const cj usj))
    (hf : fe.base.findH σ.store cj = some (.ctorInfo cvj nP nF ind)) : HC fe σ.store m h cj usj cvj nP nF ind := ⟨hfn, hv, hf⟩

/-- The head's name has no link. -/
theorem headK_far (hfn : Red.appFnS σ.store m = some h) (hv : σ.store.viewE? h = some (.const cj usj)) (hf : fe.base.findH σ.store cj = none) :
    headK fe σ.store m = .far := by rw [hk_const hfn hv, hf]

/-- The head's name has a link to another record than a constructor's. -/
theorem headK_noctor {c : CInfoH} (hfn : Red.appFnS σ.store m = some h) (hv : σ.store.viewE? h = some (.const cj usj)) (hf : fe.base.findH σ.store cj = some c)
    (hc : ∀ cvj nP nF ind, c ≠ .ctorInfo cvj nP nF ind) : headK fe σ.store m = .other := by
  rw [hk_const hfn hv, hf]
  cases c <;> first | rfl | exact absurd rfl (hc _ _ _ _)

end Head

/-! ## Memory -/

/-- ENV's base word and ENV out of the environment's cells. -/
theorem env_split (S : BitVec 64) (e : EnvImg) : ∃ Rest, EnvCells S e = ((S + 1248#64) ↦₆₄ e.eb) ∗ ((e.eb ↦₆₄* e.ews) ∗ Rest) := by
  refine ⟨((e.rb ↦₆₄* e.rws) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)), ?_⟩
  unfold EnvCells; ac_rfl

/-- A written word of the frame is a word of the frame. -/
theorem cell_region {m : DataMem} {a v : BitVec 64} {F : SepProp} (h : m ⊨ (a ↦₆₄ v) ∗ F) : m ⊨ memRegion a 8 ∗ F :=
  SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) h

/-- The frame's words 1 and 3, written, are words of the frame. -/
theorem frame_region {m : DataMem} {ra : Int64} {t : MachineData} {dv a a' v v' b : BitVec 64} {F : SepProp} (h : m ⊨ FrameS ra t dv (a ↦₆₄ v) (a' ↦₆₄ v') b ∗ F) :
    m ⊨ FrameS ra t dv (memRegion a 8) (memRegion a' 8) b ∗ F := by
  refine SepProp.Satisfies.mono (sepConj_mono_left ?_) h
  unfold FrameS
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono
    (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **A read of a CREC's word, stated by the proof**: `r` the CREC's address, `c` = 8 j + b the byte, inside a step goal whose memory holds the knot's cells. -/
theorem wpS_crec {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {S B : BitVec 64}
    {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} (j b c : Nat) (w : Width)
    (hP : P ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B xc ∗ F) (hE : ∀ S, EnvCells S xc.env ⊢ (a ↦₆₄* ws) ∗ anyHeap)
    (hw : WrOK a (8 * ws.length)) (hN : 8 * ws.length ≤ 2 ^ 64) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b) (hin : b + w.bytes ≤ 8)
    (hj : o + j < ws.length)
    (h : MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w (BitVec.ofNat w.bits (ConLecheX86.Prove.Store.fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) →
      RdOK (r + BitVec.ofNat 64 c) w.bytes → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  h (IotaRecA.rd_fld (IotaRecA.kcells_env W hP (hE S)) hr hc hin hj) (IotaRecA.rdok_fld hw hr (by lia) hN)

/-- The recursor's record in its area, at the call's environment. -/
theorem rec_area {n : Nat} {x : A W} {t : MachineData} (h0 : EA W n x t) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), ConLecheX86.Prove.F7.IotaRec.RecArea x.x.env x.a.base ws lim ∧
      x.a.R = x.a.base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o (.recInfo x.a.cv x.a.mI x.a.rP x.a.isK x.a.rules) ∧ lim ≤ ws.length ∧
      WrOK x.a.base (8 * ws.length) ∧ x.a.base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ ∀ S, EnvCells S x.x.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨ws, lim, o, hra, hR, hcr⟩ := IotaRec.crecAt_area h0.hxi
  obtain ⟨h1, h2, h3, h4⟩ := IotaRecA.area_split hra h0.hrep.2.2.1.1 h0.hacc.2.2.1
  exact ⟨ws, lim, o, hra, hR, hcr, h1, h2, h3, h4⟩

/-- The body's stack pointer: its place in the stack area, for a call. -/
theorem call_area {n : Nat} {x : A W} {t s : MachineData} (h0 : E0 W n x t) (hf : FP W x t s) :
    s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by
  have h1 := h0.hlo1
  unfold cStackSlack at h1
  have ht72 : 72 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by rw [hf.hsp]; exact sub72_toNat ht72
  have h2 := h0.hal
  refine ⟨by lia, ?_, by lia⟩
  have := h0.harea.below (n := 80) (by lia)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hf.hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
