import X86Arm.Image

/-!
# From the checker's theorem to the AArch64 program

`twoStep_arm`: what the release proves about the two calls of an x86-64 text (`Strong.TwoStepStatementWith`), at every
placement and for whatever an answer claims, holds of every AArch64 program that `translate` makes of that text
(`TwoStep`, `X86Arm/Statement.lean`).
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)
open Kraken.X64 (Host)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap X86WP.Heap.SepProp ConLecheX86.Check ConLecheX86.Check.Strong

/-! ## Runs -/

theorem allP_of {Rd Rd' Wr : Nat → Prop} {Ex post} (hr : ∀ x, Rd x → Rd' x) :
    ∀ {e : Kraken.X64.Effects}, V2.AllP Rd Wr Ex post e → AllP Rd' Wr Ex post e
  | .done _, h => h
  | @Kraken.Effects.undefined _ _ _ cont, h => fun v => allP_of hr (e := cont v) (h v)
  | .require_read_access _ _, h => ⟨fun x a b => hr x (h.1 x a b), allP_of hr h.2⟩
  | .require_write_access _ _, h => ⟨h.1, allP_of hr h.2⟩
  | .require_exec_access _ _, h => ⟨h.1, allP_of hr h.2⟩
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .divide_error, h => h.elim
  | .unaligned_sp .., h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | .nonmem_rmw .., h => h.elim

theorem eventually_step {State : Type} {T T' : State → (State → Prop) → Prop} (hT : ∀ s post, T s post → T' s post)
    {post : State → Prop} {s : State} (h : Eventually T post s) : Eventually T' post s := by
  induction h with
  | done s h => exact .done s h
  | step s mid h _ ih => exact .step s mid (hT _ _ h) ih

theorem outside_stuckA (q : AProg) [l : WellFormedLayout q] {ra : Int64} (ho : ¬ Inside q ra) :
    ZeroSizePrefix (q.toExecutable.directivesAtAddress ra) [] := by
  refine (dirs_at q ra).resolve_right ?_
  rintro ⟨m, d, hm, zm, em⟩
  have h1 := q.toExecutable.sizeBefore_le (m + 1)
  rw [size_eq q hm, Program.map_size_toExecutable_eq] at h1
  have h1 : q.toExecutable.sizeBefore m + l.size m ≤ Program.size q := h1
  exact ho ⟨q.toExecutable.sizeBefore m, by omega, em.symm⟩

/-- A run that ends at an address outside the program ends there the first time it is there. -/
theorem firstReach {Rd Wr : Nat → Prop} {Ex} (q : AProg) [l : WellFormedLayout q] {ra : Int64} (ho : ¬ Inside q ra)
    {post : Kraken.AArch64.MachineState → Prop} (hp : ∀ s, post s → s.pc = ra) {s : Kraken.AArch64.MachineState}
    (h : Eventually (stepA Rd Wr Ex q.toExecutable) post s) :
    FirstReach (stepA Rd Wr Ex q.toExecutable) (fun s => s.pc = ra) post s := by
  induction h with
  | done s h => exact .done s (hp s h) h
  | step s mid h1 _ ih =>
    by_cases e : s.pc = ra
    · obtain ⟨d, v⟩ := s
      subst e
      have h2 : mid ⟨d, v⟩ := by
        unfold stepA Kraken.AArch64.Executable.step at h1
        dsimp only at h1
        rw [Kraken.AArch64.Directives.interp_directivesAtAddress_of_zeroSizePrefix (outside_stuckA q ho)] at h1
        exact h1
      exact ih _ h2
    · exact .step s mid e h1 ih

/-! ## The state -/

theorem rel_view (t : AData) : Rel .none (view t) (abs t) :=
  ⟨fun r => by cases r <;> rfl, rfl, frel_none _ _⟩

theorem view_of_rel {g : Live} {s : XData} {t : AData} (h : Rel g s (abs t)) :
    (view t).regs = s.regs ∧ (view t).dmem = s.dmem := by
  refine ⟨?_, h.mem⟩
  have e (r) := h.reg r
  have f {x y : UInt64} (h : x.toBitVec = y.toBitVec) : x = y := UInt64.toBitVec_inj.mp h
  obtain ⟨⟨a, b, c, d, i, j, k, l, m, n, o, p, q, r, u, v⟩, _, _, _, _⟩ := s
  simp only [view, Kraken.X64.Reg64s.mk.injEq]
  exact ⟨f (e .rax), f (e .rbx), f (e .rcx), f (e .rdx), f (e .rsi), f (e .rdi), f (e .rsp), f (e .rbp), f (e .r8),
    f (e .r9), f (e .r10), f (e .r11), f (e .r12), f (e .r13), f (e .r14), f (e .r15)⟩

/-! ## The bytes of the work region are determined -/

theorem or_get {m1 m2 : Mem 64} {x v} (h : m2.get? x = some v) : (m1.union m2).get? x = some v := by
  rw [Std.ExtHashMap.get?_eq_getElem?] at h ⊢
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, h]; rfl

theorem rw_union {h1 h2 : Heap} (hd : h1.Disjoint h2) {x b} (h : h1.phys x = some (.rw b) ∨ h2.phys x = some (.rw b)) :
    (h1.union h2).phys x = some (.rw b) := by
  have := hd.1 x
  unfold Heap.CellDisjoint at this
  show (h1.phys x).or (h2.phys x) = _
  rcases h with h | h <;> rw [h] at this ⊢
  · rfl
  · have e : h1.phys x = none := by simpa using this
    rw [e]; rfl

/-- The memory of a return of the first call has the bytes `w` in the work region. -/
theorem work_bytes {t s : XData} {ra : Int64} {X Y : SepProp} {R : SepProp} {ad : BitVec 64} {w : List (BitVec 8)}
    (h : Ret STACK_ROOM (Satisfies ((X ∗ pointsToBytes ad w ∗ Y) ∗ R)) ra t s) (i : Nat) (hi : i < w.length) :
    s.dmem.get? (ad + .ofNat 64 i) = some (UInt8.ofBitVec w[i]) := by
  obtain ⟨_, _, _, _, m1, hm, _, _, _, m2, rfl, _, _, H, ⟨h1, _, d1, rfl, ⟨_, h2, d2, rfl, _, h3, _, d3, rfl, h4, _⟩, _⟩, hk⟩ := h
  rw [← hm]
  refine or_get (or_get (hk _ (.rw w[i]) (rw_union d1 (.inl (rw_union d2 (.inr (rw_union d3 (.inl ?_))))))))
  obtain ⟨hl, rfl⟩ := pointsToBytes_holds.mp h4
  have : (ad + BitVec.ofNat 64 i - ad).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  simp only [Heap.bytesK, this, hi, dite_true]

section
variable {L : LabelLive} {p : List (Live × XDir)} {bs : List (List ADir)} {code gap ro : XProg}
variable [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]

/-- The x86-64 program in the placement with the shift `c`, as the release's statement takes it. -/
@[instance_reducible]
def host (h4 : Four bs.flatten) (h : trBlocks L p = some bs) (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) : Host :=
  ⟨prog p, placeWf h4 h h0 c hc⟩

/-- How the text lies in the program. -/
structure Parts (p : List (Live × XDir)) (code gap ro : XProg) : Prop where
  eq : prog p = code ++ gap ++ ro
  gap : ∀ d ∈ gap, ∃ a, d = .align a none
  code : ∀ d ∈ code, ∀ a b, d ≠ .align a b
  ro : ∀ d ∈ ro, ∀ i, d ≠ .instr i

theorem Parts.at (hp : Parts p code gap ro) (h4 : Four bs.flatten) (h : trBlocks L p = some bs)
    (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) :
    letI := host h4 h h0 c hc
    Code code 0 ∧ Code ro (code.length + gap.length) := by
  constructor
  · show code <+: (prog p).drop 0
    rw [hp.eq, List.append_assoc]; exact List.prefix_append _ _
  · show ro <+: (prog p).drop _
    rw [hp.eq, ← List.length_append, List.drop_left]; exact List.prefix_refl _

theorem Parts.len (hp : Parts p code gap ro) : p.length = code.length + gap.length + ro.length := by
  have := congrArg List.length hp.eq
  simp only [prog, List.length_append, List.length_map] at this
  exact this

theorem Parts.text (hp : Parts p code gap ro) (h4 : Four bs.flatten) (h : trBlocks L p = some bs)
    (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) :
    @textImage (host h4 h h0 c hc) code ro 0 (code.length + gap.length) = image (arm bs) := by
  letI := host h4 h h0 c hc
  have e := whole_image h c (l1 := Host.exe.labels) (addr := Host.addrOf)
    (fun i hi => ax_eq h4 h h0 hc (Nat.le_of_lt hi)) (Nat.zero_le _)
  unfold image
  simp only [List.drop_zero] at e
  refine Eq.trans ?_ e
  rw [hp.eq, ximage_append, ximage_append]
  unfold textImage
  rw [ximage_shift, ximage_shift, ximage_none _ gap, sepConj_emp]
  · simp only [Nat.zero_add, Nat.add_zero, List.length_append]
  · intro d hd v
    obtain ⟨a, rfl⟩ := hp.gap d hd
    rfl

theorem Parts.data (hp : Parts p code gap ro) (h4 : Four bs.flatten) (h : trBlocks L p = some bs)
    (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) {x : Nat}
    (hx : @V2.ImageSet (host h4 h h0 c hc) code ro 0 (code.length + gap.length) x) : ImageSet (arm bs) x := by
  letI := host h4 h h0 c hc
  obtain ⟨k, d, hd, hb⟩ : ∃ k d, (prog p)[k]? = some d ∧
      V2.InBlock (Host.addrOf k).toBitVec (ConLecheX86.Check.dirImage d (Host.addrOf k)).length x := by
    rcases hx with ⟨i, d, hi, hb⟩ | ⟨i, d, hi, hb⟩
    · have := (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨0 + i, d, ?_, hb⟩
      rw [hp.eq, List.append_assoc, Nat.zero_add, List.getElem?_append_left this]; exact hi
    · refine ⟨code.length + gap.length + i, d, ?_, hb⟩
      rw [hp.eq, ← List.length_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hi
  obtain ⟨f, hk⟩ := prog_get hd
  have ha : Host.addrOf k = ax p bs c k :=
    ax_eq h4 h h0 hc (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hk).1)
  rw [ha] at hb
  exact imageSet_mem h c hd hb

theorem Parts.own (hp : Parts p code gap ro) (h4 : Four bs.flatten) (h : trBlocks L p = some bs)
    (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) {x : Nat}
    (hx : @V2.CodeSet (host h4 h h0 c hc) code 0 x) : OwnSet (arm bs) x := by
  letI := host h4 h h0 c hc
  have hl := hp.len
  have hn : code.length ≤ p.length := by omega
  have h00 : pos p bs c 0 = 0 := by
    have := place_before h4 h h0 hc (Nat.zero_le _)
    rw [← this]; rfl
  refine codeSet_own h (c := c) (m := 0) hn ?_ h0 ?_ ?_
  · intro j d _ hj hd a
    rw [hp.eq, List.append_assoc, List.getElem?_append_left hj] at hd
    exact hp.code d (List.mem_of_getElem? hd) a none
  · refine tail_clean h fun j d hj hd i => ?_
    rw [hp.eq, List.append_assoc, List.getElem?_append_right hj] at hd
    rcases List.mem_append.mp (List.mem_of_getElem? hd) with hd | hd
    · obtain ⟨a, rfl⟩ := hp.gap d hd
      exact fun e => by cases e
    · exact hp.ro d hd i
  · have e1 : Host.addrOf 0 = ax p bs c 0 := ax_eq h4 h h0 hc (Nat.zero_le _)
    have e2 : Host.exe.sizeBefore (0 + code.length) = pos p bs c code.length := by
      rw [Nat.zero_add]; exact place_before h4 h h0 hc hn
    unfold V2.CodeSet at hx
    rw [e1, e2] at hx
    rw [h00]
    exact hx

/-! ## The first call -/

/-- `ReturnedParse` of an x86-64 state, without the program counter. -/
def QParse (q : AProg) [Layout q] (P : CallArgs → List (BitVec 8) → Prop) (a : CallArgs) (R : SepProp) (ra : Int64)
    (t : AData) (s : XData) : Prop :=
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (postParse q a w ∗ R)) ra (view t) s ∧ (s.regs.rax.toBitVec = V2.PARSED → P a w)) ∧
  V2.KeptAtReturn (view t) s ∧ 1 ≤ s.regs.rax.toNat ∧ s.regs.rax.toNat ≤ 4

/-- `ReturnedFold` of an x86-64 state, without the program counter. -/
def QFold (q : AProg) [Layout q] (Claim : CallArgs → BitVec 64 → Prop) (a : CallArgs) (R : SepProp) (ra : Int64)
    (t : AData) (s : XData) : Prop :=
  Ret STACK_ROOM (Satisfies (postFold q a ∗ R)) ra (view t) s ∧
  V2.KeptAtReturn (view t) s ∧ s.regs.rax.toNat < 4 ∧ Claim a s.regs.rax.toBitVec

theorem parse_x (hp : Parts p code gap ro) (h4 : Four bs.flatten) (h : trBlocks L p = some bs)
    (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) {P} (hx : letI := host h4 h h0 c hc;
      ParseStepAt (ParseConcl P code ro) code ro 0 (code.length + gap.length))
    {a : CallArgs} {R : SepProp} {ra : Int64} {t : AData}
    (h1 : Call STACK_ROOM (Satisfies (preParse (arm bs) a ∗ R)) ra (view t)) (h2 : CallOk (arm bs) a ra t) :
    letI := placeWf h4 h h0 c hc
    Eventually (stepX (ReadParse (arm bs) a t) (WriteSet a (view t))
        (@V2.ExecIn (host h4 h h0 c hc) code 0) (prog p).toExecutable)
      (fun x => x.pc = ra ∧ QParse (arm bs) P a R ra t x.data)
      ⟨view t, @Labels.label! (prog p).toExecutable.labels V2.PARSE_ENTRY⟩ := by
  have ht := hp.text h4 h h0 c hc
  have r := @hx a R ra (view t) (by unfold callPre; rw [ht]; exact h1) h2.1
    (fun x hw hm => h2.2.1 x hw (hp.own h4 h h0 c hc hm))
  unfold ParseConcl at r
  refine eventually_weaken _ _ _ _ ?_ (eventually_step (fun s post hs => allP_of (fun x hx => ?_) hs) r)
  · rintro s ⟨g1, ⟨w, g2, g3, g4⟩, g5⟩
    unfold callPostParse at g3
    rw [ht] at g3
    exact ⟨g1, ⟨w, g2, g3, g4⟩, g5⟩
  · exact hx.imp id (Or.imp id (hp.data h4 h h0 c hc))

theorem fold_x (hp : Parts p code gap ro) (h4 : Four bs.flatten) (h : trBlocks L p = some bs)
    (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) {P Claim} (hx : letI := host h4 h h0 c hc;
      FoldStepAt P (FoldConcl Claim code ro) code ro 0 (code.length + gap.length))
    {a : CallArgs} {w : List (BitVec 8)} {R : SepProp} {ra : Int64} {t : AData} (hP : P a w) (hw : w.length = a.wlen)
    (h1 : Call STACK_ROOM (Satisfies (preFold (arm bs) a w ∗ R)) ra (view t)) (h2 : CallOk (arm bs) a ra t) :
    letI := placeWf h4 h h0 c hc
    Eventually (stepX (ReadFold (arm bs) a t) (WriteSet a (view t))
        (@V2.ExecIn (host h4 h h0 c hc) code 0) (prog p).toExecutable)
      (fun x => x.pc = ra ∧ QFold (arm bs) Claim a R ra t x.data)
      ⟨view t, @Labels.label! (prog p).toExecutable.labels V2.FOLD_ENTRY⟩ := by
  have ht := hp.text h4 h h0 c hc
  have r := @hx a w R ra (view t) hP hw (by unfold callPreFold; rw [ht]; exact h1) h2.1
    (fun x hw hm => h2.2.1 x hw (hp.own h4 h h0 c hc hm))
  unfold FoldConcl at r
  refine eventually_weaken _ _ _ _ ?_ (eventually_step (fun s post hs => allP_of (fun x hx => ?_) hs) r)
  · rintro s ⟨g1, g3, g5⟩
    unfold callPostFold at g3
    rw [ht] at g3
    exact ⟨g1, g3, g5⟩
  · exact hx.imp id (hp.data h4 h h0 c hc)

/-- Two returns of the first call in the same state have the same bytes in the work region. -/
theorem same_work {q : AProg} [Layout q] {P1 P2 a R ra t s} (h1 : QParse q P1 a R ra t s) (h2 : QParse q P2 a R ra t s) :
    QParse q (fun a w => P1 a w ∧ P2 a w) a R ra t s := by
  obtain ⟨⟨w, e1, r1, c1⟩, k⟩ := h1
  obtain ⟨⟨w', e2, r2, c2⟩, _⟩ := h2
  have : w' = w := by
    apply List.ext_getElem (e2.trans e1.symm)
    intro i i1 i2
    have a1 := work_bytes r2 i i1
    have a2 := work_bytes r1 i i2
    have := Option.some.inj (a1.symm.trans a2)
    exact congrArg UInt8.toBitVec this
  subst this
  exact ⟨⟨w', e1, r1, fun e => ⟨c1 e, c2 e⟩⟩, k⟩

end

/-- **The checker's theorem, for AArch64.** Let the two-call statement hold of the x86-64 text with the code `code` and
the read-only data `ro`, with any claim `Claim`. Then it holds, with the same claim, of the program `q` that `translate`
makes of `code`, a gap and `ro`, whatever flags the annotation of `p` names, if none is live at the two entries. -/
theorem twoStep_arm {Claim : CallArgs → BitVec 64 → Prop} {code gap ro : XProg}
    (hx : TwoStepStatementWith Claim code ro) {L : LabelLive} {p : List (Live × XDir)} {q : AProg}
    (h : translate L p = some q) (hp : p.map Prod.snd = code ++ gap ++ ro) (hg : ∀ d ∈ gap, ∃ a, d = .align a none)
    (hparse : L V2.PARSE_ENTRY = some .none) (hfold : L V2.FOLD_ENTRY = some .none) : TwoStep q Claim := by
  obtain ⟨hC, e1, e2, hx, _⟩ := hx
  unfold translate at h
  split at h
  case isFalse => cases h
  rename_i h0
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  replace h := hbs
  have hlab : Program.labels (arm bs) = Program.labels (prog p) := labels_eq h
  have hparts : Parts p code gap ro := by
    refine ⟨hp, hg, fun d hd a b e => ?_, fun d hd i e => ?_⟩
    · subst e
      have := List.all_eq_true.mp hC.formsNamed _ hd
      cases this
    · subst e
      have := hC.base.roData _ hd
      cases this
  have hmem {n} (hn : n ∈ Program.labels code) : n ∈ Program.labels (arm bs) := by
    rw [hlab, prog, hp]
    unfold Program.labels at hn ⊢
    rw [List.filterMap_append, List.filterMap_append]
    exact List.mem_append_left _ (List.mem_append_left _ hn)
  refine ⟨hmem e1, hmem e2, ?_, fun h64 l h4 => ?_⟩
  · have hgl : Program.labels gap = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro d hd
      obtain ⟨a, rfl⟩ := hg d hd
      rfl
    have := hC.base.labelsNodup
    rw [hlab, prog, hp]
    unfold Program.labels at this hgl ⊢
    rw [List.filterMap_append] at this
    rw [List.filterMap_append, List.filterMap_append, hgl, List.append_nil]
    exact this
  have c1 := hparts.at h4 h h0 1 (by omega)
  have c2 := hparts.at h4 h h0 2 (by omega)
  obtain ⟨P1, p1, f1⟩ := @hx h64 (host h4 h h0 1 (by omega)) _ _ c1.1 c1.2
  obtain ⟨P2, p2, f2⟩ := @hx h64 (host h4 h h0 2 (by omega)) _ _ c2.1 c2.2
  have entry {n} (hn : L n = some .none) : At p bs .none
      (letI := placeWf h4 h h0 1 (by omega); @Labels.label! (prog p).toExecutable.labels n)
      (letI := placeWf h4 h h0 2 (by omega); @Labels.label! (prog p).toExecutable.labels n)
      (@Labels.label! (arm bs).toExecutable.labels n) := by
    obtain ⟨g, hg, ha⟩ := label_at h4 h h0 hn
    have e : g = .none := by simpa using hg
    exact e ▸ ha
  refine ⟨fun a w => P1 a w ∧ P2 a w, ?_, ?_⟩
  · intro a R ra t hcall hok
    have r1 := parse_x hparts h4 h h0 1 (by omega) p1 hcall hok
    have r2 := parse_x hparts h4 h h0 2 (by omega) p2 hcall hok
    have r := runs_return h4 h h0 hok.2.2 r1 r2 (entry hparse) (rel_view t)
    refine firstReach _ hok.2.2 (fun s hs => hs.1) (eventually_weaken _ _ _ _ ?_ r)
    rintro ⟨d, v⟩ ⟨g1, s, g2, g3, g4⟩
    obtain ⟨v1, v2⟩ := view_of_rel g2
    obtain ⟨⟨w, k1, k2, k3⟩, k4, k5⟩ := same_work g3 g4
    have hrax : d.regs.X0 = s.regs.rax := congrArg Kraken.X64.Reg64s.rax v1
    refine ⟨g1, ⟨w, k1, ?_, by dsimp only; rw [hrax]; exact k3⟩, ?_, by dsimp only; rw [hrax]; exact k5⟩
    · unfold Ret at k2 ⊢
      dsimp only at k2 ⊢
      unfold SavedRegs at k2 ⊢
      rw [v1, v2]
      exact ⟨k2.1, rfl, k2.2.2⟩
    · unfold V2.KeptAtReturn at k4 ⊢
      dsimp only
      rw [v2]; exact k4
  · rintro a w R ra t ⟨hP1, hP2⟩ hw hcall hok
    have r1 := fold_x hparts h4 h h0 1 (by omega) f1 hP1 hw hcall hok
    have r2 := fold_x hparts h4 h h0 2 (by omega) f2 hP2 hw hcall hok
    have r := runs_return h4 h h0 hok.2.2 r1 r2 (entry hfold) (rel_view t)
    refine firstReach _ hok.2.2 (fun s hs => hs.1) (eventually_weaken _ _ _ _ ?_ r)
    rintro ⟨d, v⟩ ⟨g1, s, g2, ⟨k2, k4, k5⟩, _⟩
    obtain ⟨v1, v2⟩ := view_of_rel g2
    have hrax : d.regs.X0 = s.regs.rax := congrArg Kraken.X64.Reg64s.rax v1
    refine ⟨g1, ?_, ?_, by dsimp only; rw [hrax]; exact k5⟩
    · unfold Ret at k2 ⊢
      dsimp only at k2 ⊢
      unfold SavedRegs at k2 ⊢
      rw [v1, v2]
      exact ⟨k2.1, rfl, k2.2.2⟩
    · unfold V2.KeptAtReturn at k4 ⊢
      dsimp only
      rw [v2]; exact k4

end X86Arm
