import ConLecheX86.Prove.F11.NestState.AcceptBase
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestSt.Accept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.Accept

open ConLecheX86.Prove.F11.Nest (KeyRO KChain NsCells NsAcc NfsChain GrpRO)

variable (T : TierI) [XHost]

/-! ## The GRP record, opened -/

/-- The GRP's two parts: the count word and the entry words, both read-only. -/
def GrpOpen (G : BitVec 64) (gws : List (BitVec 64)) (n : Nat) : SepProp :=
  (G ↦₆₄ᵣ BitVec.ofNat 64 n) ∗ ((G + 8#64) ↦₆₄ᵣ* gws)

/-- What the GRP's words say. -/
structure GrpOK (gws : List (BitVec 64)) (G : BitVec 64) (grp : List (Handle × Handle)) : Prop where
  len : gws.length = grp.length
  ent : ∀ i (h : i < grp.length), (lo32 gws i).toNat = (grp[i]).1 ∧ (hi32 gws i).toNat = (grp[i]).2
  lt : grp.length < 2 ^ 64
  rd : RdOK G (8 + 8 * grp.length)
  le : 8 * (grp.length + 1) ≤ 2 ^ 64

/-- `8 * (n + 1)` is the view's way of writing the rounds' `8 + 8 * n`. -/
theorem grp_bytes (n : Nat) : 8 * (n + 1) = 8 + 8 * n := by lia

theorem GrpOpen_RO {gws : List (BitVec 64)} {G : BitVec 64} {grp : List (Handle × Handle)}
    (h : GrpOK gws G grp) : GrpOpen G gws grp.length ⊢ GrpRO G grp :=
  Entails.sepExists_right gws
    (pure_intro ⟨h.len, h.ent, by rw [grp_bytes]; exact h.rd, h.le⟩)

/-! ## The KEY the text builds on its stack -/

/-- **The KEY view introduced**: the three words read-only with the key's facts and its `ds` list. -/
theorem keyRO_intro {A dsp : BitVec 64} {kw : List (BitVec 64)} {k : NestKey}
    (h1 : kw.length = 3) (h2 : (lo32 kw 0).toNat = k.cname) (h3 : (hi32 kw 0).toNat = k.lvls)
    (h4 : (lo32 kw 2).toNat = k.ds.length) (h5 : RdOK A 24) (h6 : kw.getD 1 0#64 = dsp) :
    (A ↦₆₄ᵣ* kw) ∗ HsRO dsp k.ds ⊢ KeyRO A k := by
  refine Entails.sepExists_right kw (entails_trans (pure_intro (show kw.length = 3 ∧
    (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧ (lo32 kw 2).toNat = k.ds.length ∧
    RdOK A 24 from ⟨h1, h2, h3, h4, h5⟩)) ?_)
  rw [h6]
  exact Entails.refl _

/-- The ghost of a lent call of `ib_key_in`: the chain's head and keys, the probe KEY's address and three
words, the key they stand for, and the address of its `ds` list. -/
structure KIKw where
  c : BitVec 64
  ks : List NestKey
  K : BitVec 64
  kw : List (BitVec 64)
  k : NestKey
  dsp : BitVec 64

/-- What the probe KEY's words say. -/
def KIKw.facts (x : KIKw) : Prop :=
  x.kw.length = 3 ∧ (lo32 x.kw 0).toNat = x.k.cname ∧ (hi32 x.kw 0).toNat = x.k.lvls ∧
    (lo32 x.kw 2).toNat = x.k.ds.length ∧ RdOK x.K 24 ∧ x.kw.getD 1 0#64 = x.dsp

/-- `keyInC` with the probe KEY's words named and nothing kept of the post (the caller keeps its own copies of
the read-only parts). -/
def keyInKwC : Contract KIKw where
  pre x _ := (x.K ↦₆₄ᵣ* x.kw) ∗ (KChain x.c x.ks ∗ HsRO x.dsp x.k.ds)
  args x t := (t.regs.rdi.toBitVec = x.c ∧ t.regs.rsi.toBitVec = x.K) ∧ x.facts
  post _ _ _ := anyHeap
  res x _ s := s.regs.rax.toBitVec = (if x.ks.contains x.k then 1#64 else 0#64)

/-- The probe KEY's words read-only, with the facts and the `ds` list, are the KEY. -/
theorem kikw_keyRO {x : KIKw} (hf : x.facts) :
    (x.K ↦₆₄ᵣ* x.kw) ∗ HsRO x.dsp x.k.ds ⊢ KeyRO x.K x.k :=
  keyRO_intro hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2

/-- **`ib_key_in` refined to the ghost with the KEY's words.** -/
theorem keyIn_kw_meets {e : Int64} (h : keyInC.Meets 0 e) : keyInKwC.Meets 0 e := by
  refine Contract.Meets.refine h fun y t m R hargs _ _ => ?_
  refine ⟨⟨y.c, y.ks, y.K, y.k⟩, emp, ?_, hargs.1, trivial, ?_, fun s hr => hr, fun a s hs => hs.elim⟩
  · rw [sepConj_emp]
    show keyInKwC.pre y t.noMem ⊢ KChain y.c y.ks ∗ KeyRO y.K y.k
    simp only [keyInKwC]
    rw [sepConj_left_comm]
    exact sepConj_mono_right (kikw_keyRO hargs.2)
  · intro s
    rw [sepConj_emp]
    exact entails_anyHeap _

/-- **`ib_key_in` with the probe KEY lent**: the caller hands its own 24 bytes over read-only and has them back
owned at the return. -/
theorem keyIn_lent_meets {e : Int64} (h : keyInC.Meets 0 e) :
    (lendC keyInKwC (fun x _ => (x.K ↦₆₄* x.kw))
      (fun x _ => KChain x.c x.ks ∗ HsRO x.dsp x.k.ds) (fun _ _ _ => emp)).Meets 0 e :=
  meets_lend (keyIn_kw_meets h) _ (fun x _ => (x.K ↦₆₄ᵣ* x.kw)) _ _
    (fun x _ => lends_words64 x.K x.kw)
    (fun _ _ => Entails.refl _)
    (fun _ _ _ => by rw [emp_sepConj]; exact entails_anyHeap _)
    (fun _ _ _ => NoRO.emp)

/-! ## The state at a round of the loop -/

/-- The state after the first `i` entries of the group: the keys the model's fold has gathered, the active
chain and the constructors' records as they were. -/
@[reducible] def nsAt (a : AGArgs) (i : Nat) : NestState :=
  { a.ns with keys := keysAt a.k.lvls a.k.ds a.grp a.ns.keys i }

/-! ## The cuts -/

/-- The cuts of `ib_nest_accept_group`: the entry, and the loop head with the entries done `i`, the state's KEY
chain head `kh` and list `ks`, the room's top `rti`, the on-stack KEY's words `kws`, the GRP's words `gws`, and
the three heads of the state the function does not touch. -/
inductive Cut where
  | entry
  | loop (i : Nat) (kh ah nh nn : BitVec 64) (rti dsp : BitVec 64)
      (kws gws : List (BitVec 64))

/-- The registers at the loop head (`t` the entry's state). -/
def LoopRegs (x : IArgs T AGArgs) (t s : MachineData) (i : Nat) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧
    s.regs.rbx.toBitVec = x.a.C ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧
    s.regs.r12.toBitVec.toNat = x.a.grp.length - i ∧
    s.regs.r13.toBitVec = x.a.G + 8#64 + BitVec.ofNat 64 (8 * i) ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The facts of the round at the loop head. -/
structure LoopOK (x : IArgs T AGArgs) (i : Nat) (rti : BitVec 64) (kws : List (BitVec 64))
    (dsp : BitVec 64) : Prop where
  ile : i ≤ x.a.grp.length
  /-- The KEY's name field holds whatever the round before wrote (at `i = 0` whatever was on the stack): the
  text writes `KEY_CNAME` inside the round, after the test, so no round may claim it at the head. Its other
  fields are already the seed's, which is all a round needs. -/
  fields : kws.length = 3 ∧ (hi32 kws 0).toNat = x.a.k.lvls ∧ kws.getD 1 0#64 = dsp ∧
    (lo32 kws 2).toNat = x.a.k.ds.length
  rtle : x.rt.toNat ≤ rti.toNat
  room : IbRoomOK x.rb rti x.rl

/-- The entry's facts, kept through the loop. -/
structure LoopFix (x : IArgs T AGArgs) (t : MachineData) (gws : List (BitVec 64))
    (dsp : BitVec 64) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  grp : GrpOK gws x.a.G x.a.grp
  rep : KRep T.V x.fe x.x x.σ
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  /-- 80, not 72: the frame is 72 bytes, and a round of the loop CALLS (`ib_key_in`, `ib_alloc`), so the 8
  bytes below the frame must be the callee's return slot, taken out of the stack area. -/
  need : x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat
  room0 : IbRoomOK x.rb x.rt x.rl
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  nsacc : NsAcc x.a.C
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  saved : Kraken.X64.SysV.SavedRegs t t

def LoopMem (x : IArgs T AGArgs) (t : MachineData) (ra : Int64) (R : SepProp) (i : Nat)
    (kh ah nh nn rti dsp : BitVec 64) (kws gws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb rti x.rl ∗
      KeyRO x.a.K x.a.k ∗ HsRO dsp x.a.k.ds ∗ GrpOpen x.a.G gws x.a.grp.length ∗
      NsOpen x.a.C kh ah nh nn (nsAt x.a i) ∗
      ((t.regs.rsp.toBitVec - 72#64) ↦₆₄* kws) ∗
      memRegion (t.regs.rsp.toBitVec - 48#64) 16 ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗
      RoomBytes x.rt (rti.toNat - x.rt.toNat)) ∗ R)

/-- The cut table. -/
def cuts (x : IArgs T AGArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_nest_accept_group"
    | .loop .. => "ib_nest_accept_group__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (acceptC T).args x s ∧ (acceptC T).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop i _ _ _ _ rti dsp kws gws => fun s =>
        LoopRegs T x t s i ∧ LoopOK T x i rti kws dsp ∧ LoopFix T x t gws dsp
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((acceptC T).pre x t.noMem ∗ R))
    | .loop i kh ah nh nn rti dsp kws gws => fun _ =>
        SepProp.Satisfies (LoopMem T x t ra R i kh ah nh nn rti dsp kws gws)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop i .. => fun _ => x.a.grp.length - i

/-! ## The stack frame: 72 bytes -/

/-- The stack area `[lo, r)` of the entry is the frame's pieces (24 bytes of KEY, 16 spare, four saved words)
beside the area below the frame. -/
theorem frame72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 72#64) 24 ∗ (memRegion (r - 48#64) 16 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 72#64).toNat - lo.toNat)))))) := by
  have hr := r.isLt
  have e72 : (r - 72#64).toNat = r.toNat - 72 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have s0 := memRegion_split (r - 72#64) 24 48 (by lia)
  have s1 := memRegion_split (r - 48#64) 16 32 (by lia)
  have s2 := memRegion_split (r - 32#64) 8 24 (by lia)
  have s3 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s4 := memRegion_split (r - 16#64) 8 8 (by lia)
  have a0 : r - 72#64 + BitVec.ofNat 64 24 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a1 : r - 48#64 + BitVec.ofNat 64 16 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s0 s1 s2 s3 s4
  rw [a0] at s0; rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4
  rw [memRegion_split_below (n := 72) h, e72]
  show memRegion (r - 72#64) 72 ∗ _ = _
  rw [s0, s1, s2, s3, s4]
  simp only [sepConj_assoc]

/-- A word list owns its bytes. -/
theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    simp only [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons w ws ih =>
    rw [pointsToWords64_cons, List.length_cons,
      show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia, memRegion_split _ 8 _ (by simp at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by simp at h; lia))

/-! ## Opening the precondition -/

theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem pre_eq (x : IArgs T AGArgs) (t : MachineData) :
    (acceptC T).pre x t = (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ ((KeyRO x.a.K x.a.k ∗ GrpRO x.a.G x.a.grp) ∗ NsCells x.a.C x.a.ns) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) :=
  rfl

end ConLecheX86.F2.Prove.F11.NestSt.Accept
