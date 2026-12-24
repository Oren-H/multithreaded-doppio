import ConLecheX86.F2.Prove.Lvl.Nf.TopFrame

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf.Top

variable [XHost]

/-- The frame's base. -/
def fp (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 241128#64

/-- What a call gives. -/
structure TEnv (x : Flat.Args) (t : MachineData) : Prop where
  r15 : t.regs.r15.toBitVec = x.B
  rdi : t.regs.rdi.toBitVec.toNat = x.u
  rsi : t.regs.rsi.toBitVec.toNat = x.v
  wf : x.st.WF2
  ar : ArenaOK2 x.st x.us
  dl : x.st.decodeL x.u = some x.l
  dm : x.st.decodeL x.v = some x.m
  room : x.lo.toNat + 321200 ≤ t.regs.rsp.toBitVec.toNat
  rd : RdOK x.B (4 * x.us.length)
  area : StackArea x.lo t.regs.rsp.toBitVec

theorem TEnv.fp_toNat {x : Flat.Args} {t : MachineData} (h : TEnv x t) : (fp t).toNat + 241128 = t.regs.rsp.toBitVec.toNat := by
  have := h.room
  have := t.regs.rsp.toBitVec.isLt
  unfold fp
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

theorem TEnv.wr {x : Flat.Args} {t : MachineData} (h : TEnv x t) : WrOK (fp t) 241136 := by
  have h1 := h.fp_toNat
  have h2 := h.room
  refine h.area.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)]; lia

theorem TEnv.frame {x : Flat.Args} {t : MachineData} (h : TEnv x t) : FrameOK (fp t) := by
  have h1 := h.fp_toNat
  have h2 := h.area.2.1
  exact ⟨by lia, h.wr.within (by rw [BitVec.sub_self]; decide)⟩

/-- The saved registers and the return cell, at the frame's end. -/
def Sav (F : BitVec 64) (ra : Int64) (t : MachineData) : SepProp :=
  ((F + 241096#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((F + 241104#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((F + 241112#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((F + 241120#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((F + 241128#64) ↦₆₄ ra.toBitVec)

/-- The memory behind the opening. -/
def BM (x : Flat.Args) (F : BitVec 64) (f : Fr) (v : BitVec 32) (a b : BitVec 64) (K : SepProp) : SepProp :=
  FrM F f ∗ Own F v a b ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo (F.toNat - x.lo.toNat) ∗ K

/-- The same with the frame as bytes. -/
def OM (x : Flat.Args) (F : BitVec 64) (K : SepProp) : SepProp := memRegion F 241096 ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo (F.toNat - x.lo.toNat) ∗ K

omit [XHost] in
theorem BM_OM {x : Flat.Args} {F : BitVec 64} {f : Fr} (h : FrLen f) (v : BitVec 32) (a b : BitVec 64) (K : SepProp) : BM x F f v a b K ⊢ OM x F K := by
  unfold BM OM
  rw [← sepConj_assoc]
  exact sepConj_mono_left (frame_close h v a b)

/-- The registers that hold behind the opening. -/
structure At0 (t s : MachineData) : Prop where
  sp : s.regs.rsp.toBitVec = fp t
  rbp : s.regs.rbp.toBitVec = fp t
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

/-! ## The zero words -/

section
variable {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {F : BitVec 64} {G : SepProp}

set_option maxHeartbeats 2000000 in
theorem clear0 (hF : s.regs.rbp.toBitVec = F) (hW : WrOK F 241096) (h : wpS rest Q E s (Satisfies ((F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ G))) :
    wpS (⸨prog|
      movq $0, (%rbp)
      movq $0, 8(%rbp)
      movq $0, 16(%rbp)
      movq $0, 24(%rbp)⸩ ++ rest) Q E s (Satisfies (memRegion F 32 ∗ G)) := by
  simp only [List.cons_append, List.nil_append]
  rw [region4]
  rw [four_zero] at h
  subst hF
  xstep
  exact wpS_conseq (fun m hm => by xsep hm) h

set_option maxHeartbeats 2000000 in
theorem clear1 (hF : s.regs.rbp.toBitVec = F) (hW : WrOK F 241096) (h : wpS rest Q E s (Satisfies (((F + 32#64) ↦₆₄* List.replicate 8 0#64) ∗ G))) :
    wpS (⸨prog|
      movq $0, 32(%rbp)
      movq $0, 40(%rbp)
      movq $0, 48(%rbp)
      movq $0, 56(%rbp)
      movq $0, 64(%rbp)
      movq $0, 72(%rbp)
      movq $0, 80(%rbp)
      movq $0, 88(%rbp)⸩ ++ rest) Q E s (Satisfies (memRegion (F + 32#64) 64 ∗ G)) := by
  simp only [List.cons_append, List.nil_append]
  rw [Flat.region8]
  rw [eight_zero] at h
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  subst hF
  xstep
  exact wpS_conseq (fun m hm => by xsep hm) h

set_option maxHeartbeats 2000000 in
theorem clear2 (hF : s.regs.rbp.toBitVec = F) (hW : WrOK F 241096) (h : wpS rest Q E s (Satisfies (((F + 96#64) ↦₆₄* List.replicate 8 0#64) ∗ G))) :
    wpS (⸨prog|
      movq $0, 96(%rbp)
      movq $0, 104(%rbp)
      movq $0, 112(%rbp)
      movq $0, 120(%rbp)
      movq $0, 128(%rbp)
      movq $0, 136(%rbp)
      movq $0, 144(%rbp)
      movq $0, 152(%rbp)⸩ ++ rest) Q E s (Satisfies (memRegion (F + 96#64) 64 ∗ G)) := by
  simp only [List.cons_append, List.nil_append]
  rw [Flat.region8]
  rw [eight_zero] at h
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  subst hF
  xstep
  exact wpS_conseq (fun m hm => by xsep hm) h

set_option maxHeartbeats 2000000 in
theorem clear3 (hF : s.regs.rbp.toBitVec = F) (hW : WrOK F 241096) (h : wpS rest Q E s (Satisfies (((F + 160#64) ↦₆₄* List.replicate 8 0#64) ∗ G))) :
    wpS (⸨prog|
      movq $0, 160(%rbp)
      movq $0, 168(%rbp)
      movq $0, 176(%rbp)
      movq $0, 184(%rbp)
      movq $0, 192(%rbp)
      movq $0, 200(%rbp)
      movq $0, 208(%rbp)
      movq $0, 216(%rbp)⸩ ++ rest) Q E s (Satisfies (memRegion (F + 160#64) 64 ∗ G)) := by
  simp only [List.cons_append, List.nil_append]
  rw [Flat.region8]
  rw [eight_zero] at h
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  subst hF
  xstep
  exact wpS_conseq (fun m hm => by xsep hm) h

set_option maxHeartbeats 2000000 in
theorem clear4 (hF : s.regs.rbp.toBitVec = F) (hW : WrOK F 241096) (h : wpS rest Q E s (Satisfies (((F + 224#64) ↦₆₄* List.replicate 8 0#64) ∗ G))) :
    wpS (⸨prog|
      movq $0, 224(%rbp)
      movq $0, 232(%rbp)
      movq $0, 240(%rbp)
      movq $0, 248(%rbp)
      movq $0, 256(%rbp)
      movq $0, 264(%rbp)
      movq $0, 272(%rbp)
      movq $0, 280(%rbp)⸩ ++ rest) Q E s (Satisfies (memRegion (F + 224#64) 64 ∗ G)) := by
  simp only [List.cons_append, List.nil_append]
  rw [Flat.region8]
  rw [eight_zero] at h
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  subst hF
  xstep
  exact wpS_conseq (fun m hm => by xsep hm) h

/-- The bits as four runs of eight words. -/
theorem bits_four (F : BitVec 64) : ((F + 32#64) ↦₆₄* List.replicate 32 0#64) = ((F + 32#64) ↦₆₄* List.replicate 8 0#64) ∗ ((F + 96#64) ↦₆₄* List.replicate 8 0#64) ∗
    ((F + 160#64) ↦₆₄* List.replicate 8 0#64) ∗ ((F + 224#64) ↦₆₄* List.replicate 8 0#64) := by
  have h : ∀ (o n : Nat), ((F + BitVec.ofNat 64 o) ↦₆₄* List.replicate (8 + n) 0#64) = ((F + BitVec.ofNat 64 o) ↦₆₄* List.replicate 8 0#64) ∗ ((F + BitVec.ofNat 64 (o + 64)) ↦₆₄* List.replicate n 0#64) := fun o n => by
    rw [← List.replicate_append_replicate, ConLecheX86.WordArrays.pointsToWords64_append, List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 := h 32 24
  have h2 := h 96 16
  have h3 := h 160 8
  exact h1.trans (by rw [show 32 + 64 = 96 from rfl, h2, show 96 + 64 = 160 from rfl, h3])

theorem bits_region (F : BitVec 64) : memRegion (F + 32#64) 256 = memRegion (F + 32#64) 64 ∗ memRegion (F + 96#64) 64 ∗ memRegion (F + 160#64) 64 ∗ memRegion (F + 224#64) 64 := by
  have h : ∀ (o n : Nat), 64 + n ≤ 2 ^ 64 → memRegion (F + BitVec.ofNat 64 o) (64 + n) = memRegion (F + BitVec.ofNat 64 o) 64 ∗ memRegion (F + BitVec.ofNat 64 (o + 64)) n := fun o n hn => by
    rw [memRegion_split _ 64 n hn, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 := h 32 192 (by decide)
  have h2 := h 96 128 (by decide)
  have h3 := h 160 64 (by decide)
  exact h1.trans (by rw [show 32 + 64 = 96 from rfl, h2, show 96 + 64 = 160 from rfl, h3])

end

section
variable {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {F : BitVec 64} {G : SepProp}

/-- **The 36 zero words.** -/
theorem clear (hF : s.regs.rbp.toBitVec = F) (hW : WrOK F 241096) (h : wpS rest Q E s (Satisfies ((F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ ((F + 32#64) ↦₆₄* List.replicate 32 0#64) ∗ G))) :
    wpS (⸨prog|
      movq $0, (%rbp)
      movq $0, 8(%rbp)
      movq $0, 16(%rbp)
      movq $0, 24(%rbp)⸩ ++ (⸨prog|
      movq $0, 32(%rbp)
      movq $0, 40(%rbp)
      movq $0, 48(%rbp)
      movq $0, 56(%rbp)
      movq $0, 64(%rbp)
      movq $0, 72(%rbp)
      movq $0, 80(%rbp)
      movq $0, 88(%rbp)⸩ ++ (⸨prog|
      movq $0, 96(%rbp)
      movq $0, 104(%rbp)
      movq $0, 112(%rbp)
      movq $0, 120(%rbp)
      movq $0, 128(%rbp)
      movq $0, 136(%rbp)
      movq $0, 144(%rbp)
      movq $0, 152(%rbp)⸩ ++ (⸨prog|
      movq $0, 160(%rbp)
      movq $0, 168(%rbp)
      movq $0, 176(%rbp)
      movq $0, 184(%rbp)
      movq $0, 192(%rbp)
      movq $0, 200(%rbp)
      movq $0, 208(%rbp)
      movq $0, 216(%rbp)⸩ ++ (⸨prog|
      movq $0, 224(%rbp)
      movq $0, 232(%rbp)
      movq $0, 240(%rbp)
      movq $0, 248(%rbp)
      movq $0, 256(%rbp)
      movq $0, 264(%rbp)
      movq $0, 272(%rbp)
      movq $0, 280(%rbp)⸩ ++ rest)))))  Q E s (Satisfies (memRegion F 32 ∗ memRegion (F + 32#64) 256 ∗ G)) := by
  rw [bits_region]
  rw [bits_four] at h
  have h4 := wpS_conseq (M := Satisfies (((F + 224#64) ↦₆₄* List.replicate 8 0#64) ∗ ((F + 160#64) ↦₆₄* List.replicate 8 0#64) ∗ ((F + 96#64) ↦₆₄* List.replicate 8 0#64) ∗
    ((F + 32#64) ↦₆₄* List.replicate 8 0#64) ∗ (F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ G)) (fun m hm => Satisfies.mono (by xent) hm) h
  have h3 := wpS_conseq (M := Satisfies (((F + 160#64) ↦₆₄* List.replicate 8 0#64) ∗ ((F + 96#64) ↦₆₄* List.replicate 8 0#64) ∗ ((F + 32#64) ↦₆₄* List.replicate 8 0#64) ∗
    (F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ memRegion (F + 224#64) 64 ∗ G)) (fun m hm => Satisfies.mono (by xent) hm) (clear4 hF hW h4)
  have h2 := wpS_conseq (M := Satisfies (((F + 96#64) ↦₆₄* List.replicate 8 0#64) ∗ ((F + 32#64) ↦₆₄* List.replicate 8 0#64) ∗ (F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗
    memRegion (F + 160#64) 64 ∗ memRegion (F + 224#64) 64 ∗ G)) (fun m hm => Satisfies.mono (by xent) hm) (clear3 hF hW h3)
  have h1 := wpS_conseq (M := Satisfies (((F + 32#64) ↦₆₄* List.replicate 8 0#64) ∗ (F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ memRegion (F + 96#64) 64 ∗ memRegion (F + 160#64) 64 ∗
    memRegion (F + 224#64) 64 ∗ G)) (fun m hm => Satisfies.mono (by xent) hm) (clear2 hF hW h2)
  have h0 := wpS_conseq (M := Satisfies ((F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ memRegion (F + 32#64) 64 ∗ memRegion (F + 96#64) 64 ∗ memRegion (F + 160#64) 64 ∗
    memRegion (F + 224#64) 64 ∗ G)) (fun m hm => Satisfies.mono (by xent) hm) (clear1 hF hW h1)
  exact wpS_conseq (fun m hm => Satisfies.mono (by xent) hm) (clear0 hF hW h0)

/-- A cell that holds whatever stood there. -/
theorem wpS_open8 {p : Program} {a : BitVec 64} (h : ∀ v, wpS p Q E s (Satisfies ((a ↦₆₄ v) ∗ G))) : wpS p Q E s (Satisfies (memRegion a 8 ∗ G)) := by
  intro k hk
  obtain ⟨hh, hp, hc⟩ := hk
  rw [memRegion_eight, sepExists_sepConj] at hp
  obtain ⟨v, hp⟩ := hp
  exact h v k ⟨hh, hp, hc⟩

end

/-- The stack area with the frame and the four saved registers apart. -/
theorem TEnv.parts {x : Flat.Args} {t : MachineData} (hE : TEnv x t) : memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) =
    memRegion x.lo ((fp t).toNat - x.lo.toNat) ∗ memRegion (fp t) 241096 ∗ memRegion (fp t + 241096#64) 8 ∗ memRegion (fp t + 241104#64) 8 ∗ memRegion (fp t + 241112#64) 8 ∗
      memRegion (fp t + 241120#64) 8 := by
  have hF := hE.fp_toNat
  have hroom := hE.room
  have hr := t.regs.rsp.toBitVec.isLt
  obtain ⟨F, hF'⟩ : ∃ F, fp t = F := ⟨_, rfl⟩
  rw [hF'] at hF ⊢
  have h : ∀ (o a n : Nat), a + n ≤ 2 ^ 64 → memRegion (F + BitVec.ofNat 64 o) (a + n) = memRegion (F + BitVec.ofNat 64 o) a ∗ memRegion (F + BitVec.ofNat 64 (o + a)) n := fun o a n hn => by
    rw [memRegion_split _ a n hn, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 : memRegion F (241096 + 32) = memRegion F 241096 ∗ memRegion (F + 241096#64) 32 := memRegion_split F 241096 32 (by decide)
  rw [show t.regs.rsp.toBitVec.toNat - x.lo.toNat = (F.toNat - x.lo.toNat) + (241096 + 32) by lia, memRegion_split x.lo _ _ (by lia),
    show x.lo + BitVec.ofNat 64 (F.toNat - x.lo.toNat) = F by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia, h0,
    show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, h 241096 8 24 (by decide), show (24 : Nat) = 8 + 16 from rfl, h 241104 8 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, h 241112 8 8 (by decide)]

/-- The memory at the return. -/
theorem mem_back {x : Flat.Args} {t : MachineData} (hE : TEnv x t) (R : SepProp) (ra : Int64) :
    OM x (fp t) (Sav (fp t) ra t ∗ R) ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (Flat.Cells x t.regs.rsp.toBitVec ∗ R) := by
  unfold OM Sav Flat.Cells
  rw [memRegion_zero, emp_sepConj, hE.parts, show fp t + 241128#64 = t.regs.rsp.toBitVec by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) ?_
  xent

/-! ## The calls -/

section
variable {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {aw : Width}

/-- **A call of `lvl_nf_go`** at 1,000 levels of nesting. -/
theorem call_go {x : Flat.Args} {t : MachineData} (hE : TEnv x t) (hgo : goC.Meets (Kraken.Labels.label! "lvl_nf_go")) {f : Fr} {σ : St} {h : Nat} {l : Level} {v : BitVec 32} {a b : BitVec 64} {K : SepProp}
    (hs : At0 t s) (hdi : s.regs.rdi.toBitVec.toNat = h) (hdl : x.st.decodeL h = some l) (h12 : s.regs.r12.toBitVec = At (fp t + 33096#64) σ.pool.length) (h13 : s.regs.r13.toBitVec.toNat = σ.b)
    (hst : StOK x.st f 1000 σ) (hok : Ok σ)
    (cont : ∀ (f' : Fr) (s' : MachineData), FrLen f' → GoRes ⟨⟨x.B, x.st, x.us⟩, fp t, f, 1000, σ, h, l⟩ f' (afterP s s') (go 1000 l σ) → At0 t (afterP s s') →
      wpS rest Q E (afterP s s') (Satisfies (BM x (fp t) f' v a b K))) :
    wpS (.instr (.regular aw .W64 (.call (.rel (.sub (.label "lvl_nf_go") .after_current_instruction)))) :: rest) Q E s (Satisfies (BM x (fp t) f v a b K)) := by
  have hF := hE.fp_toNat
  have hroom := hE.room
  have hrs : s.regs.rsp.toBitVec.toNat = (fp t).toNat := by rw [hs.sp]
  have harb : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hE.area.below (n := 241136) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 241136 = s.regs.rsp.toBitVec - 8#64 by rw [hs.sp]; unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  refine wpS_callP hgo (⟨⟨x.B, x.st, x.us⟩, fp t, f, 1000, σ, h, l⟩ : GoA) x.lo (F := Own (fp t) v a b ∗ K) ?_ hs.df harb (by show x.lo.toNat + goNeed 1000 + 8 ≤ _; unfold goNeed; lia)
    ⟨hE.frame, ⟨hE.wf, hE.ar, hE.rd⟩, hs.rbp, by show s.regs.r15.toBitVec = x.B; rw [hs.r15]; exact hE.r15, hdi, hdl, h12, h13, hst, hok⟩ ?_
  · rw [hs.sp, show goC.mem (⟨⟨x.B, x.st, x.us⟩, fp t, f, 1000, σ, h, l⟩ : GoA) = X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM (fp t) f from rfl]
    unfold BM; xent
  · intro f' s' ⟨hl, hr⟩
    refine wpS_conseq (fun m hm => ?_) (cont f' s' hl hr ⟨hs.sp, hs.rbp, hs.r14, hs.r15, rfl⟩)
    rw [hs.sp, show goC.out (⟨⟨x.B, x.st, x.us⟩, fp t, f, 1000, σ, h, l⟩ : GoA) f' = X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM (fp t) f' from rfl] at hm
    unfold BM; xsep hm

/-- **A call of `lvl_nf_below`** with two lists of the pool. -/
theorem call_below {x : Flat.Args} {t : MachineData} (hE : TEnv x t) (hbe : belowC.Meets (Kraken.Labels.label! "lvl_nf_below")) {f : Fr} {p q : Nat × Nat} {n : Nat} {v : BitVec 32} {a b : BitVec 64}
    {K : SepProp} (hs : At0 t s) (hl : FrLen f) (hp : p.1 ≤ p.2) (hp2 : p.2 ≤ 5200) (hq : q.1 ≤ q.2) (hq2 : q.2 ≤ 5200) (hdi : s.regs.rdi.toBitVec = At (fp t + 33096#64) p.1)
    (hsi : s.regs.rsi.toBitVec = At (fp t + 33096#64) p.2) (hdx : s.regs.rdx.toBitVec = At (fp t + 33096#64) q.1) (hcx : s.regs.rcx.toBitVec = At (fp t + 33096#64) q.2)
    (h13 : s.regs.r13.toBitVec.toNat = n)
    (cont : ∀ (s' : MachineData), s'.regs.r12 = s.regs.r12 → (match belowL (pcs f.W q.1 (q.2 - q.1)) (pcs f.W p.1 (p.2 - p.1)) n with
        | none => (afterP s s').regs.rax.toBitVec = 0#64
        | some (y, b') => (afterP s s').regs.rax.toBitVec = BitVec.ofNat 64 (1 + y.toNat) ∧ (afterP s s').regs.r13.toBitVec.toNat = b') → At0 t (afterP s s') →
      wpS rest Q E (afterP s s') (Satisfies (BM x (fp t) f v a b K))) :
    wpS (.instr (.regular aw .W64 (.call (.rel (.sub (.label "lvl_nf_below") .after_current_instruction)))) :: rest) Q E s (Satisfies (BM x (fp t) f v a b K)) := by
  have hF := hE.fp_toNat
  have hroom := hE.room
  have hFt := hE.frame.top
  have hrs : s.regs.rsp.toBitVec.toNat = (fp t).toNat := by rw [hs.sp]
  have hPt : (fp t + 33096#64).toNat = (fp t).toNat + 33096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hPw : WrOK (fp t + 33096#64) 208000 := hE.frame.wr.within (by rw [show fp t + 33096#64 - fp t = 33096#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have harb : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hE.area.below (n := 241136) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 241136 = s.regs.rsp.toBitVec - 8#64 by rw [hs.sp]; unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  refine wpS_callP hbe (⟨fp t + 33096#64, f.W, p.1, p.2 - p.1, q.1, q.2 - q.1, n⟩ : BelowA) x.lo
    (F := (Limits (fp t) ∗ Tab (fp t) f.bits f.tab ∗ ((fp t + 288#64) ↦₃₂ f.left) ∗ ((fp t + 292#64) ↦₃₂ f.dep) ∗ ((fp t + 296#64) ↦₃₂ f.np)) ∗ Own (fp t) v a b ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ K)
    ?_ hs.df harb (by show x.lo.toNat + 8 + 8 ≤ _; lia)
    ⟨⟨hl.W, by show 0 < (fp t + 33096#64).toNat; lia, by show (fp t + 33096#64).toNat + 208000 < 2 ^ 64; lia, hPw⟩, hdi, by show s.regs.rsi.toBitVec = At _ (p.1 + (p.2 - p.1)); rw [Nat.add_sub_cancel' hp]; exact hsi, hdx,
      by show s.regs.rcx.toBitVec = At _ (q.1 + (q.2 - q.1)); rw [Nat.add_sub_cancel' hq]; exact hcx, by show p.1 + (p.2 - p.1) ≤ 5200; lia, by show q.1 + (q.2 - q.1) ≤ 5200; lia, h13⟩ ?_
  · rw [hs.sp, show belowC.mem (⟨fp t + 33096#64, f.W, p.1, p.2 - p.1, q.1, q.2 - q.1, n⟩ : BelowA) = ((fp t + 33096#64) ↦₆₄* f.W) from rfl]
    unfold BM FrM; xent
  · intro y s' ⟨h12, hr⟩
    refine wpS_conseq (fun m hm => ?_) (cont s' h12 hr ⟨hs.sp, hs.rbp, hs.r14, hs.r15, rfl⟩)
    rw [hs.sp, show belowC.out (⟨fp t + 33096#64, f.W, p.1, p.2 - p.1, q.1, q.2 - q.1, n⟩ : BelowA) y = ((fp t + 33096#64) ↦₆₄* f.W) from rfl] at hm
    unfold BM FrM; xsep hm

end

end ConLecheX86.F2.Prove.Lvl.Nf.Top
