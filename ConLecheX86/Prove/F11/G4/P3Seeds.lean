import ConLecheX86.Prove.F11.G4.P3Nfs
import ConLecheX86.Prove.F11.G4.P3SpecSF
import X86WP.Heap.LendContract

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof (wpS_exP wpS_callA am_bind_ok allLive_ext ro_HsRO addr_succ)

def b0 : Program := ⸨prog|
ib_class_seeds:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  leaq 32(%rsp), %rax
  movq $1, 0(%rax)
  movq 32(%rdi), %r9
  movq %r9, 8(%rax)
  movl 4(%rdi), %r9d
  movq %r9, 16(%rax)
  movq %rsi, 24(%rax)
  movq %rdx, 32(%rax)
  movq %rcx, %rbx
  movq %r8, %rbp
  imulq $24, %r8, %rdi
  addq $8, %rdi
  callq ib_alloc
  movq %rax, 24(%rsp)
  movq $0, 0(%rax)
  leaq 8(%rax), %r12⸩

def b1 : Program := ⸨prog|
ib_class_seeds__major:
  testq %rbp, %rbp
  je ib_class_seeds__ret
  movl 16(%rbx), %eax
  cmpl $4294967295, %eax
  jne ib_class_seeds__next
  movl 0(%rbx), %eax
  movl 4(%rbx), %ecx
  movl 8(%rbx), %edx
  movl %eax, 0(%r12)
  movl %ecx, 4(%r12)
  movl %edx, 16(%r12)
  movl %edx, 20(%r12)
  movl %edx, %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 8(%r12)
  xorl %r13d, %r13d⸩

def b2 : Program := ⸨prog|
ib_class_seeds__ds:
  movl 16(%r12), %ecx
  cmpq %rcx, %r13
  jae ib_class_seeds__seeded
  movq 0(%rsp), %rax
  movq 24(%rbx), %rcx
  movl 0(%rcx,%r13,4), %r8d
  movq 8(%rax), %rdi
  movl 0(%rax), %esi
  movl 60(%rax), %edx
  movl 4(%rax), %ecx
  callq ib_replace_apps
  leaq 32(%rsp), %rdi
  movl %eax, %esi
  callq ib_replace_fvars
  movq 8(%r12), %rcx
  movl %eax, 0(%rcx,%r13,4)
  addq $1, %r13
  jmp ib_class_seeds__ds⸩

def b3 : Program := ⸨prog|
ib_class_seeds__seeded:
  movq 24(%rsp), %rax
  addq $1, 0(%rax)
  addq $24, %r12⸩

def b4 : Program := ⸨prog|
ib_class_seeds__next:
  addq $64, %rbx
  subq $1, %rbp
  jmp ib_class_seeds__major⸩

def b5 : Program := ⸨prog|
ib_class_seeds__ret:
  movq 24(%rsp), %rax
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-! ## The model, one class and one parameter at a time -/

/-! ## Memory helpers -/

variable [XHost]

omit [XHost] in
/-- Every 4-byte list is the little-endian bytes of one 32-bit word (P2's, as `bytesW_W64_surj`). -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

omit [XHost] in
/-- A 4-byte region is one u32 cell, contents any (P2's, as `memRegion_eight`). -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

omit [XHost] in
theorem noro_KnotWords (S lim : BitVec 64) (φ : Nat) (e : Bool) : SepProp.NoRO (KnotWords S lim φ e) := by
  unfold KnotWords LimitCell FuelCell TowerCell
  exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.pointsTo64 _ _))

omit [XHost] in
theorem noro_IbRoom (S b t l : BitVec 64) : SepProp.NoRO (IbRoom S b t l) := by
  unfold IbRoom
  exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.memRegion _ _)))

omit [XHost] in
theorem lends_words (a : BitVec 64) (ws : List (BitVec 64)) : Lends (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws) :=
  Lends.pointsToWords64 a ws

/-! ## `ib_replace_fvars` with the FVMAP lent read-only -/

variable (T : TierI)

/-- What the caller passes to `ib_replace_fvars` beside the lent FVMAP words: the facts and the two lists. -/
def fvRest (mA : BitVec 64) (mws : List (BitVec 64)) : FvMap → SepProp
  | .keyMap ds holes => ⌜mws.length = 5 ∧ mws.getD 0 0#64 = 1#64 ∧ (mws.getD 2 0#64).toNat = ds.length ∧
      (mws.getD 4 0#64).toNat = holes.length ∧ RdOK mA 40⌝ ∗
      HsRO (mws.getD 1 0#64) ds ∗ HsRO (mws.getD 3 0#64) holes
  | _ => ⌜False⌝

omit [XHost] in
theorem post6 {φ : Prop} {A B C X D G : SepProp} :
    ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ X ∗ D ∗ G) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ G)) ∗ anyHeap := by
  refine Entails.pure_left (fun hφ => ?_)
  refine SepProp.entails_trans ?_ (sepConj_mono_left (SepProp.pure_intro hφ))
  refine SepProp.entails_trans (Entails.of_eq (by ac_rfl : (A ∗ B ∗ C ∗ X ∗ D ∗ G) = (A ∗ B ∗ C ∗ D ∗ G) ∗ X)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-! ## The frame and the cuts -/

omit [XHost] in
/-- The stack area at the entry, the frame of thirteen words below `r` split off. -/
theorem frame13 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 104#64) 8 ∗ (memRegion (r - 96#64) 8 ∗
      (memRegion (r - 88#64) 8 ∗ (memRegion (r - 80#64) 8 ∗ (memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 104#64).toNat - lo.toNat))))))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 104) h]
  rw [show (104 : Nat) = 8 * (12 + 1) from rfl, ClassesNfsProof.mr8 _ 12 (by decide),
    ClassesNfsProof.mr8 _ 11 (by decide), ClassesNfsProof.mr8 _ 10 (by decide), ClassesNfsProof.mr8 _ 9 (by decide),
    ClassesNfsProof.mr8 _ 8 (by decide), ClassesNfsProof.mr8 _ 7 (by decide), ClassesNfsProof.mr8 _ 6 (by decide),
    ClassesNfsProof.mr8 _ 5 (by decide), ClassesNfsProof.mr8 _ 4 (by decide), ClassesNfsProof.mr8 _ 3 (by decide),
    ClassesNfsProof.mr8 _ 2 (by decide), ClassesNfsProof.mr8 _ 1 (by decide), show 8 * 1 = 8 from rfl]
  have e0 : r - BitVec.ofNat 64 (8 * (12 + 1)) = r - 104#64 := rfl
  have e1 : r - 104#64 + 8#64 = r - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 96#64 + 8#64 = r - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 88#64 + 8#64 = r - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 80#64 + 8#64 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 64#64 + 8#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : r - 32#64 + 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e13 : r.toNat - 8 * (12 + 1) - lo.toNat = (r - 104#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  simp only [sepConj_assoc]

/-- The NCTX facts (`NctxRO`'s pure part), kept from the entry. -/
def NcOK (cA : BitVec 64) (cw : List (BitVec 64)) (ctx : NestCtx) : Prop :=
  cw.length = 8 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      (hi32 cw 7).toNat = ctx.lvls ∧ ctx.params.length = ctx.nP ∧ RdOK cA 64

/-- Every seed made has its key live (`sig.res`, `NestN.KeyLive`). -/
def VsLive (σ : RState) (vs : List (NestKey × Nat)) : Prop :=
  ∀ s ∈ vs, ConLecheX86.Prove.F11.NestN.KeyLive σ.store s.1

def WsLive (σ : RState) (ws : List (BitVec 32)) : Prop := ∀ w ∈ ws, LiveE σ.store w.toNat

/-- Every list of a seed made lies in the room between `rt0` and the top `rt`. -/
def DasOK (rt0 rt : BitVec 64) (vs : List (NestKey × Nat)) (dAs : List (BitVec 64)) : Prop :=
  ∀ p ∈ vs.zip dAs, rt0.toNat ≤ p.2.toNat ∧ p.2.toNat + 4 * p.1.1.ds.length ≤ rt.toNat

omit [XHost] in
theorem DasOK.mono {rt0 rt rt' : BitVec 64} {vs : List (NestKey × Nat)} {dAs : List (BitVec 64)}
    (h : DasOK rt0 rt vs dAs) (hle : rt.toNat ≤ rt'.toNat) : DasOK rt0 rt' vs dAs :=
  fun p hp => ⟨(h p hp).1, Nat.le_trans (h p hp).2 hle⟩

omit [XHost] in
theorem mem_zip_snoc {α β : Type} {l : List α} {r : List β} {x : α} {y : β} {p : α × β}
    (h : l.length = r.length) (hp : p ∈ (l ++ [x]).zip (r ++ [y])) : p ∈ l.zip r ∨ p = (x, y) := by
  first
  | (rw [List.zip_append h] at hp; simpa using hp)
  | (rw [List.zip_append h.symm] at hp; simpa using hp)

omit [XHost] in
theorem seedsEnd_eq (rt : BitVec 64) (n : Nat) : seedsEnd rt n = rt + BitVec.ofNat 64 (8 + 24 * n) := by
  unfold seedsEnd; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- The gap chain of no list. -/
theorem seedsGaps_self (e e' : BitVec 64) (h : e = e') : SepProp.emp ⊢ SeedsGaps e [] [] e' := by
  subst h
  show SepProp.emp ⊢ ⌜e.toNat ≤ e.toNat⌝ ∗ RoomBytes e (e.toNat - e.toNat)
  rw [Nat.sub_self, roomBytes_zero]
  exact pure_intro (Nat.le_refl _)

omit [XHost] in
/-- **A list at `d` and the room's bytes after it, appended to the gap chain** (a KEY made). -/
theorem seedsGaps_snoc (sd : NestKey × Nat) (d r : BitVec 64) :
    ∀ (e : BitVec 64) (vs : List (NestKey × Nat)) (dAs : List (BitVec 64)), dAs.length = vs.length →
    (d + BitVec.ofNat 64 (4 * sd.1.ds.length)).toNat ≤ r.toNat →
    SeedsGaps e vs dAs d ∗ RoomBytes (d + BitVec.ofNat 64 (4 * sd.1.ds.length))
        (r.toNat - (d + BitVec.ofNat 64 (4 * sd.1.ds.length)).toNat) ⊢
      SeedsGaps e (vs ++ [sd]) (dAs ++ [d]) r
  | e, [], [], _, hle => by
    show (⌜e.toNat ≤ d.toNat⌝ ∗ RoomBytes e (d.toNat - e.toNat)) ∗ _ ⊢
      ⌜e.toNat ≤ d.toNat⌝ ∗ RoomBytes e (d.toNat - e.toNat) ∗
        (⌜(d + BitVec.ofNat 64 (4 * sd.1.ds.length)).toNat ≤ r.toNat⌝ ∗
          RoomBytes (d + BitVec.ofNat 64 (4 * sd.1.ds.length))
            (r.toNat - (d + BitVec.ofNat 64 (4 * sd.1.ds.length)).toNat))
    rw [sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (pure_intro hle))
  | e, v :: vs, dA :: dAs, hl, hle => by
    show (⌜e.toNat ≤ dA.toNat⌝ ∗ RoomBytes e (dA.toNat - e.toNat) ∗
        SeedsGaps (dA + BitVec.ofNat 64 (4 * v.1.ds.length)) vs dAs d) ∗ _ ⊢
      ⌜e.toNat ≤ dA.toNat⌝ ∗ RoomBytes e (dA.toNat - e.toNat) ∗
        SeedsGaps (dA + BitVec.ofNat 64 (4 * v.1.ds.length)) (vs ++ [sd]) (dAs ++ [d]) r
    rw [sepConj_assoc, sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right
      (seedsGaps_snoc sd d r _ vs dAs (by simpa using hl) hle))
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

omit [XHost] in
/-- **The KEY's end, in the room**: the list's empty rest (no bytes) and the room's bytes from the list's end to
the top join the gap chain. -/
theorem gaps_close (e d r : BitVec 64) (vs : List (NestKey × Nat)) (dAs : List (BitVec 64)) (sd : NestKey × Nat)
    (n : Nat) (hn : sd.1.ds.length = n) (hl : dAs.length = vs.length)
    (hle : (d + BitVec.ofNat 64 (4 * n)).toNat ≤ r.toNat) :
    memRegion (d + BitVec.ofNat 64 (4 * n)) (4 * (n - n)) ∗
      memRegion (d + BitVec.ofNat 64 (4 * n)) (r.toNat - (d + BitVec.ofNat 64 (4 * n)).toNat) ∗
        SeedsGaps e vs dAs d ⊢
      SeedsGaps e (vs ++ [sd]) (dAs ++ [d]) r := by
  subst hn
  rw [Nat.sub_self, Nat.mul_zero, memRegion_zero, emp_sepConj, sepConj_comm]
  exact SepProp.entails_trans (sepConj_mono_right (memRegion_entails_roomBytes _ _))
    (seedsGaps_snoc sd d r e vs dAs hl hle)

/-- The KEY being written at `k` for the class `M` (its list at `dA`): `KEY_CNAME`, `KEY_LVLS`, `KEY_DS`, `KEY_NPC`,
`KEY_NDS`. -/
def KeyPart (k : BitVec 64) (M : TargetMajor) (dA : BitVec 64) : SepProp :=
  (k ↦₃₂ BitVec.ofNat 32 M.ind) ∗ ((k + 4#64) ↦₃₂ BitVec.ofNat 32 M.lvls) ∗ ((k + 8#64) ↦₆₄ dA) ∗
    ((k + 16#64) ↦₃₂ BitVec.ofNat 32 M.nPc) ∗ ((k + 20#64) ↦₃₂ BitVec.ofNat 32 M.nPc)

/-- The part of a TMAJ read beside its words: the ds list of an outside class (`TmajSeedRO`'s `match`). -/
def TsRest (M : TargetMajor) (tm : List (BitVec 64)) : SepProp :=
  match M.member with
  | none => HsRO (tmDs tm) M.ds
  | some _ => emp

theorem tsRest_none {M : TargetMajor} (tm : List (BitVec 64)) (h : M.member = none) :
    TsRest M tm = HsRO (tmDs tm) M.ds := by
  unfold TsRest; rw [h]

theorem tseed_eq (a : BitVec 64) (M : TargetMajor) :
    TmajSeedRO a M = ∃∗ tm : List (BitVec 64), ⌜TmOK M tm ∧ RdOK a 64⌝ ∗ (a ↦₆₄ᵣ* tm) ∗ TsRest M tm := by
  first
  | rfl
  | (unfold TmajSeedRO TsRest; cases M.member <;> rfl)

theorem msSeedRO_cons (a : BitVec 64) (M : TargetMajor) (ms : List TargetMajor) :
    msSeedRO a (M :: ms) = TmajSeedRO a M ∗ msSeedRO (a + 64#64) ms := rfl

theorem msSeedRO_append (a : BitVec 64) (l1 l2 : List TargetMajor) :
    msSeedRO a (l1 ++ l2) = msSeedRO a l1 ∗ msSeedRO (a + BitVec.ofNat 64 (64 * l1.length)) l2 := by
  induction l1 generalizing a with
  | nil => simp [msSeedRO, emp_sepConj]
  | cons M l1 ih =>
    simp only [List.cons_append, msSeedRO, List.length_cons, ih, sepConj_assoc]
    rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, addr_succ]

/-- **A TMAJ opened by `wpS_tseed`, closed again** (its words' facts are kept in the cut's registers). -/
theorem tseed_close {A : BitVec 64} {M : TargetMajor} {tm : List (BitVec 64)} (hok : TmOK M tm) (hrd : RdOK A 64) :
    (A ↦₆₄ᵣ* tm) ∗ TsRest M tm ⊢ TmajSeedRO A M := by
  rw [tseed_eq]; exact Entails.sepExists_right tm (pure_intro ⟨hok, hrd⟩)

omit [XHost] in
/-- A part of the memory closed by an entailment, the rest kept. -/
theorem sat_close {m : DataMem} {P C T F : SepProp} (hP : P ⊢ C ∗ F) (hc : C ⊢ T) (hm : m ⊨ P) : m ⊨ T ∗ F :=
  Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_left hc)) hm

theorem wpS_tseed {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {A : BitVec 64} {M : TargetMajor} (hP : P ⊢ TmajSeedRO A M ∗ F)
    (h : ∀ tm : List (BitVec 64), TmOK M tm → RdOK A 64 →
      wpS p Q E s (SepProp.Satisfies (((A ↦₆₄ᵣ* tm) ∗ TsRest M tm) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [tseed_eq, sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨tm, htm⟩ := holds_sepExists_iff.1 hP1
  have hf : TmOK M tm ∧ RdOK A 64 := by
    obtain ⟨h1, h2, -, -, h1p, -⟩ := htm
    rw [pure_sepConj] at h1p
    exact h1p.1
  have hd : (⌜TmOK M tm ∧ RdOK A 64⌝ ∗ (A ↦₆₄ᵣ* tm) ∗ TsRest M tm) ⊢ ((A ↦₆₄ᵣ* tm) ∗ TsRest M tm) :=
    Entails.pure_left (fun _ => Entails.refl _)
  exact h tm hf.1 hf.2 m (Satisfies.mono (sepConj_mono_left hd) ⟨hh, htm, hk⟩)

/-- **Opening a pure fact** in a `wpS` goal. -/
theorem wpS_pureP {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F G : SepProp} {φ : Prop} (hP : P ⊢ (⌜φ⌝ ∗ G) ∗ F) (h : φ → wpS p Q E s (SepProp.Satisfies (G ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  obtain ⟨hh, hP1, hk⟩ := h1
  rw [sepConj_assoc, pure_sepConj] at hP1
  exact h hP1.1 m ⟨hh, hP1.2, hk⟩

omit [XHost] in
theorem cw8 {cw : List (BitVec 64)} (h : cw.length = 8) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7, cw = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  match cw, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

omit [XHost] in
/-- A give-up at a call: the caller's frame `R` out of the callee's frame. -/
theorem end_R {F R X : SepProp} {m : DataMem} (hF : F ⊢ R ∗ X) (hm : m ⊨ anyHeap ∗ F) : m ⊨ anyHeap ∗ R := by
  refine Satisfies.mono (SepProp.entails_trans (sepConj_mono_right (SepProp.entails_trans hF
    (Entails.of_eq (sepConj_comm _ _)))) ?_) hm
  rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

omit [XHost] in
theorem rdi24 (n : Nat) (r8 : BitVec 64) (h8 : r8.toNat = n) (hn : n < 2 ^ 32) :
    (r8 * 24#64 + 8#64).toNat = 24 * n + 8 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, h8]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n * (24 % 2 ^ 64) < 2 ^ 64 by lia)]
  lia

omit [XHost] in
theorem round8_24 (n : Nat) : round8 (24 * n + 8) = 24 * n + 8 := by
  unfold round8; lia

end ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
