import ConLecheX86.F2.Prove.F7.Mask.WalkRep
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask

/-- The arguments of a walk. -/
structure WA where
  /-- the area and its words -/
  A : BitVec 64
  ws : List (BitVec 64)
  /-- the open arguments of the whole walk -/
  M : Nat
  /-- the walk's words -/
  w : MW
  /-- the node and its environment -/
  t : Handle
  V : List MV
  /-- the open arguments behind the node; 0: a question place -/
  m : Nat

/-- A walk's model: the levels below this head, the environment's view, the arguments. -/
abbrev WM := Nat → EnvV → WA → RM (Bool × MW)

/-- What a walk is called with. -/
def WA.regs (a : WA) (lv : Nat) (σ : RState) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec.toNat = a.t ∧ s.regs.rdx.toBitVec.toNat = a.m ∧ s.regs.rbp.toBitVec = a.A ∧ LiveE σ.store a.t ∧ σ.store.lbr a.t ≤ a.V.length ∧ a.m ≤ a.M ∧
    EnvR a.M σ.store a.ws a.A s.regs.rsi.toBitVec a.w.nx a.V ∧ AreaSt a.A a.ws a.M a.w lv

/-- What a walk's area says at its end. -/
def WA.ends (a : WA) (lv : Nat) (b : Bool) (w' : MW) (ws' : List (BitVec 64)) : Prop :=
  ws'.length = 2048 ∧ (b = true → AreaSt a.A ws' a.M w' lv ∧ a.w.nx ≤ w'.nx ∧ AKept a.ws ws' a.w.nx lv) ∧ (b = false → (ws'.getD 3 0#64 ≠ 0#64 ↔ w'.wait = true))

/-- The stack that a walk takes with `lv` more heads below it; `np` what `prop_pw` and `st_mk_proj` take. -/
def walkNeed (np lv : Nat) : Nat := 32 * (lv + 1) + np

variable (V : KView) [XHost]

/-- **The contract of `proj_mask_walk`** with `lv` more heads below it. -/
def walkC (mdl : WM) (np lv : Nat) : Contract (KArgs V WA) where
  pre a t := KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ (a.a.A ↦₆₄* a.a.ws) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)
  args a t := t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ a.a.regs lv a.σ t ∧ KRep V a.fe a.x a.σ ∧ a.φ ≤ fuelTop ∧
    a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧ a.lo.toNat + walkNeed np lv ≤ t.regs.rsp.toBitVec.toNat
  post a t s := ∃∗ b : Bool, ∃∗ w' : MW, ∃∗ ws' : List (BitVec 64), ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜mdl lv a.fe a.a a.σ = .ok ((b, w'), σ') ∧ s.regs.rax.toBitVec = (if b then 1#64 else 0#64) ∧ a.a.ends lv b w' ws' ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
    (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ (a.a.A ↦₆₄* ws') ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := KAcc V a.S a.B a.x ∧ (RdOK a.a.A 16384 ∧ WrOK a.a.A 16384) ∧ StackArea a.lo t.regs.rsp.toBitVec

/-- The caller's assertion at the call of a walk. -/
def WAt (y : KArgs V WA) (x : KImg V) (φ : Nat) (ws : List (BitVec 64)) (r : BitVec 64) (F : SepProp) : SepProp :=
  KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ (y.a.A ↦₆₄* ws) ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

/-- **The call of a walk.** -/
theorem wpS_callW {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {mdl : WM} {np lv : Nat} (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (walkC V mdl np lv).Meets 0 f) (y : KArgs V WA) (hmem : P ⊢ WAt V y y.x y.φ y.a.ws s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (hregs : y.a.regs lv y.σ s) (hrep : KRep V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat) (hneed : y.lo.toNat + walkNeed np lv + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : RdOK y.a.A 16384 ∧ WrOK y.a.A 16384) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (w' : MW) (ws' : List (BitVec 64)) (σ' : RState) (x' : KImg V) (φ' : Nat),
      mdl lv y.fe y.a y.σ = .ok ((b, w'), σ') → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) → y.a.ends lv b w' ws' → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (WAt V y x' φ' ws' s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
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
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ (y.a.A ↦₆₄* y.a.ws) ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [WAt]
    rw [hsplit]
    xent
  · refine ⟨?_, ?_, hregs, hrep, htop, hlo, ?_⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [walkC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨b, w', ws', σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hrax, hends, hrep', hgeom, hext, hφ, hpads⟩, hh1⟩ := hh1
    refine hret s' b w' ws' σ' x' φ' hm hrax hends hrep' hgeom hext hφ hpads mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [WAt, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

variable {V}

/-- **A walk's return**: from what stands at its `ret`. -/
theorem walkC.out_ret {mdl : WM} {np lv : Nat} {a : KArgs V WA} {F : SepProp} {ra : Int64} {t st : MachineData} (b : Bool) (w' : MW) (ws' : List (BitVec 64)) (σ' : RState)
    (x' : KImg V) (φ' : Nat) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (hkept : Kept t st)
    (hres : mdl lv a.fe a.a a.σ = .ok ((b, w'), σ') ∧ st.regs.rax.toBitVec = (if b then 1#64 else 0#64) ∧ a.a.ends lv b w' ws' ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ (a.a.A ↦₆₄* ws') ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) : (walkC V mdl np lv).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right b (Entails.sepExists_right w' (Entails.sepExists_right ws' (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (SepProp.pure_intro hres))))))

end ConLecheX86.F2.Prove.F7.Mask
