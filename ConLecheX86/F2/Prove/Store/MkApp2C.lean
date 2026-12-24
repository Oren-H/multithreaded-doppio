import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Hand.Prove.Store.HotSeq
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkApp

/-- The ghost values of a call: the abstract store, its machine image (second form), the two children. -/
structure Args where
  st : Store
  img : StoreImg2
  f : Nat
  a : Nat

/-- The key of the call: the two children packed, `f` in the low half (the probe's `r9`, `HotOK keyApp`'s key). -/
abbrev Args.k (x : Args) : BitVec 64 := pack x.f x.a
/-- The slot the probe is at after `d` steps on the key's path: 4 slots from each of its 66 places, then slot after slot. -/
abbrev Args.slotAt (x : Args) (d : Nat) : Nat := ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq x.img.tapp x.k d

/-- The node at unit `h` is not `app f a` as the probe's compares read it: its units `h+1`, `h+2` are not
`(f, a)` (`FieldsOK2`'s two units of an application). -/
def NotApp (us : List (BitVec 32)) (h f a : Nat) : Prop :=
  ¬ (us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 a)

/-- The node right behind the younger child, if there is one, is not `app f a`: what the tests before the hash table leave. -/
def NotBehind (x : Args) : Prop := x.st.node? (max x.f x.a + 3) ≠ some (.e (.app x.f x.a))

variable [XHost]

def mkAppC2 : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  args x t := StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.f).isSome ∧ (x.st.decodeE x.a).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec.toNat = x.a
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2,
    ⌜x.st.mkApp2 x.f x.a = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img'⌝ ∗
      StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img'
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img

/-- `st_mk_app` takes at most one slot's room of T_APP. -/
def AppStep (a b : StoreImg2) : Prop := b.tapp.limit = a.tapp.limit ∧ b.tapp.count ≤ a.tapp.count + 1

omit [XHost] in
theorem AppStep.refl (a : StoreImg2) : AppStep a a := ⟨rfl, Nat.le_succ _⟩

/-- `mkAppC2` with one fact more in its post: T_APP's limit as before, its count at most one more. -/
def mkAppRC : Contract Args where
  pre := mkAppC2.pre
  args := mkAppC2.args
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2,
    ⌜x.st.mkApp2 x.f x.a = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img' ∧ AppStep x.img img'⌝ ∗
      StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img'
  ends := mkAppC2.ends
  acc := mkAppC2.acc

/-- An outcome of the stronger contract is one of the weaker. -/
theorem mkAppRC_outcome {d : Nat} {x : Args} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (hst : mkAppRC.Outcome d x R ra t st) : mkAppC2.Outcome d x R ra t st := by
  rcases hst with ⟨hr, ⟨h1, h2, h3, hm⟩, h4, h5⟩ | hst
  · refine Or.inl ⟨hr, ⟨h1, h2, h3, ?_⟩, h4, h5⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (SepProp.sepConj_mono_left ?_) h) h) hm
    refine SepProp.sepExists_elim fun st' => SepProp.sepExists_elim fun img' => SepProp.pure_elim fun hp => ?_
    exact Entails.sepExists_right st' (Entails.sepExists_right img'
      (SepProp.pure_intro ⟨hp.1, hp.2.1, hp.2.2.1⟩))
  · exact Or.inr hst

/-- The ghost values of a call of `st_mk_app_swk`: those of `st_mk_app` and the probe count `d` at the entry. -/
structure SwkArgs extends Args where
  d : Nat

/-- What holds of the registers at the entry of `st_mk_app_swk`: the probe invariant of `st_mk_app` behind its
first look (`d = 0`: the walker's count starts here), at the slot `rdx` whose handle is in `rax`; the children are the halves of the key in `r9`. -/
def SwkRegs (x : SwkArgs) (t : MachineData) : Prop :=
  StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.f).isSome ∧ (x.st.decodeE x.a).isSome ∧
    t.regs.r9.toBitVec = x.k ∧ t.regs.r8.toBitVec = x.img.tapp.base ∧
    t.regs.rdx.toBitVec.toNat = x.slotAt x.d ∧ x.d = 0 ∧
    t.regs.rax.toBitVec.toNat = x.img.tapp.slot (x.slotAt x.d) ∧
    (x.img.tapp.slot (x.slotAt x.d) ≠ 0 → NotApp x.img.us (x.img.tapp.slot (x.slotAt x.d)) x.f x.a) ∧
    (∀ e, e < x.d → x.img.tapp.slot (x.slotAt e) ≠ 0 ∧ NotApp x.img.us (x.img.tapp.slot (x.slotAt e)) x.f x.a) ∧
    NotBehind x.toArgs

/-- The contract of `st_mk_app_swk`: pre the probe invariant at the entry (`SwkRegs`); memory, post, ends and
access facts are `mkAppC2`'s for `app f a`. -/
def mkAppSwkC2 : Contract SwkArgs where
  pre x t := mkAppC2.pre x.toArgs t
  args x t := SwkRegs x t
  post x t s := mkAppC2.post x.toArgs t s
  ends x t a s := mkAppC2.ends x.toArgs t a s
  acc x t := mkAppC2.acc x.toArgs t

/-- What holds of the registers at the entry of `st_mk_app_new`: the key in `r9`, and the arena ends right behind the younger
child, so that the new node stands there. -/
def NewRegs (x : Args) (t : MachineData) : Prop :=
  StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.f).isSome ∧ (x.st.decodeE x.a).isSome ∧ t.regs.r9.toBitVec = x.k ∧
    max x.f x.a + 3 = x.img.top

/-- The contract of `st_mk_app_new` (an application right behind its younger child, not entered in the table): memory, post, ends
and access facts are `mkAppC2`'s for `app f a`. -/
def mkAppNewC2 : Contract Args where
  pre x t := mkAppC2.pre x t
  args x t := NewRegs x t
  post x t s := mkAppC2.post x t s
  ends x t a s := mkAppC2.ends x t a s
  acc x t := mkAppC2.acc x t

end ConLecheX86.F2.Prove.Store.MkApp
