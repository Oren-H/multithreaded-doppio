import ConLecheX86.F2.Models.Head.Area
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.Head.Note

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head (Area)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop)

namespace ConLecheX86.F2.Prove.Head

/-- **The area's words** at the base `b`. -/
def AreaC (b : BitVec 64) (A : Area) : SepProp :=
  X86WP.Heap.pointsToWords32 (b + 128#64) A.hp ∗ X86WP.Heap.pointsToWords32 (b + 8320#64) A.rc

/-- The arguments of a routine that works on the area: its own, the area's base and words, the note's word, the least slot that an environment has. -/
structure ArA (α : Type) where
  a : α
  b : BitVec 64
  A : Area
  nt : BitVec 64
  lo : Nat

variable (V : KView) [XHost]

/-- The access facts of the area: its bytes are writable. -/
def AreaAcc (b : BitVec 64) : Prop := WrOK b 24880 ∧ b.toNat + 24880 < 2 ^ 64

/-- **The contract form.** `m a A` is the model's run, its answer and the new area. `n` bounds the stack pointer at the entry: the routines call each other,
and every level pushes, so the contracts at `n` are proved from those at smaller bounds. -/
def arC (wm : WMem V) {α β : Type} (sig : KSig α β) (m : α → Area → EnvV → RM (β × Area)) (wf : α → Nat → Area → EnvV → RState → Prop) (n : Nat) :
    Contract (KArgs V (ArA α)) where
  pre a t := KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ (AreaC a.a.b a.a.A ∗ ((a.a.b + 56#64) ↦₆₄ a.a.nt)) ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)
  args a t := t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ t.regs.rbp.toBitVec = a.a.b ∧ sig.regs a.σ a.a.a t ∧
    KRep V a.fe a.x a.σ ∧ a.φ ≤ fuelTop ∧ a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧ a.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat ∧
    wf a.a.a a.a.lo a.a.A a.fe a.σ ∧ a.a.A.Wf ∧ t.regs.rsp.toBitVec.toNat ≤ n ∧ NoteOK wm a.a.lo a.a.nt a.a.A a.σ.store a.x.kept
  post a t s := ∃∗ v : β, ∃∗ A' : Area, ∃∗ nt' : BitVec 64, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜m a.a.a a.a.A a.fe a.σ = .ok ((v, A'), σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ NoteOK wm a.a.lo nt' A' σ'.store x'.kept⌝ ∗
    (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ (AreaC a.a.b A' ∗ ((a.a.b + 56#64) ↦₆₄ nt')) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := KAcc V a.S a.B a.x ∧ AreaAcc a.a.b ∧ StackArea a.lo t.regs.rsp.toBitVec

/-- The caller's assertion at such a call. -/
def ArAt {α : Type} (y : KArgs V (ArA α)) (x : KImg V) (φ : Nat) (A : Area) (nt : BitVec 64) (r : BitVec 64) (F : SepProp) : SepProp :=
  KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ (AreaC y.a.b A ∗ ((y.a.b + 56#64) ↦₆₄ nt)) ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

/-- **The call rule.** -/
theorem wpS_callA {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {wm : WMem V} {α β : Type} {sig : KSig α β} {m : α → Area → EnvV → RM (β × Area)} {wf : α → Nat → Area → EnvV → RState → Prop} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (arC V wm sig m wf n).Meets 0 f) (y : KArgs V (ArA α))
    (hmem : P ⊢ ArAt V y y.x y.φ y.a.A y.a.nt s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (hbp : s.regs.rbp.toBitVec = y.a.b)
    (hregs : sig.regs y.σ y.a.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hwf : wf y.a.a y.a.lo y.a.A y.fe y.σ) (hA : y.a.A.Wf) (hb : s.regs.rsp.toBitVec.toNat ≤ n + 8) (hnt : NoteOK wm y.a.lo y.a.nt y.a.A y.σ.store y.x.kept)
    (hacc : KAcc V y.S y.B y.x) (haacc : AreaAcc y.a.b) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : β) (A' : Area) (nt' : BitVec 64) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a.a y.a.A y.fe y.σ = .ok ((v, A'), σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → KPadsKept y.σ.store σ'.store y.x.img x'.img → NoteOK wm y.a.lo nt' A' σ'.store x'.kept →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (ArAt V y x' φ' A' nt' s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ (AreaC y.a.b y.a.A ∗ ((y.a.b + 56#64) ↦₆₄ y.a.nt)) ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [ArAt]
    rw [hsplit]
    xent
  · refine ⟨?_, ?_, ?_, hregs, hrep, htop, hlo, ?_, hwf, hA, ?_, hnt⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · exact hbp
    · rw [hsp, hsub]; omega
    · rw [hsp, hsub]; omega
  · intro s' _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [arC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, A', nt', σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hpads, hnt'⟩, hh1⟩ := hh1
    refine hret s' v A' nt' σ' x' φ' hm hres hrep' hgeom hext hφ hpads hnt' mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [ArAt, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, haacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

variable {V} in
/-- **A return**: the outcome from the answer's facts and the memory. -/
theorem arC.out_ret {wm : WMem V} {α β : Type} {sig : KSig α β} {m : α → Area → EnvV → RM (β × Area)} {wf : α → Nat → Area → EnvV → RState → Prop} {n : Nat} {a : KArgs V (ArA α)}
    {F : SepProp} {ra : Int64} {t st : MachineData} (v : β) (A' : Area) (nt' : BitVec 64) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : m a.a.a a.a.A a.fe a.σ = .ok ((v, A'), σ') ∧ sig.res v σ' st.noMem ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧
      KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ NoteOK wm a.a.lo nt' A' σ'.store x'.kept)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ (AreaC a.a.b A' ∗ ((a.a.b + 56#64) ↦₆₄ nt')) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (arC V wm sig m wf n).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right A' (Entails.sepExists_right nt' (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (SepProp.pure_intro hres))))))

variable {V} in
/-- **A give-up.** -/
theorem arC.out_end {wm : WMem V} {α β : Type} {sig : KSig α β} {m : α → Area → EnvV → RM (β × Area)} {wf : α → Nat → Area → EnvV → RState → Prop} {n : Nat} {a : KArgs V (ArA α)}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64} (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (arC V wm sig m wf n).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

variable {V} in
/-- **A callee's give-up is the routine's.** -/
theorem arC.out_end_of {wm : WMem V} {α β : Type} {sig : KSig α β} {m : α → Area → EnvV → RM (β × Area)} {wf : α → Nat → Area → EnvV → RState → Prop} {n : Nat} {a : KArgs V (ArA α)}
    {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) : (arC V wm sig m wf n).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

end ConLecheX86.F2.Prove.Head
