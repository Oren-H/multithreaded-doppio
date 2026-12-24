import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.Prove.Env.Base
import ConLecheX86.Prove.Env.TableLemmas
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.PropPw

namespace ConLecheX86.Prove.F7.Pw164

open ConLecheX86.Prove.F7

namespace Uw6

section
variable [XHost]

omit [XHost] in
/-- One 8-byte cell off the bottom of a region. -/
theorem region8 (a : BitVec 64) (kk : Nat) (h : 8 + kk ≤ 2 ^ 64) :
    memRegion a (8 + kk) = memRegion a 8 ∗ memRegion (a + 8#64) kk :=
  memRegion_split a 8 kk h

omit [XHost] in
/-- **The frame of `prop_pw__uw_slow`**: the six registers it pushes and the pad word that makes `rsp`
16-aligned at the `call`, peeled off the top of the area below the entry's `rsp` `r`. -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h]
  have e0 : r - BitVec.ofNat 64 56 = r - 56#64 := rfl
  rw [e0, show (56 : Nat) = 8 + 48 from rfl, region8 _ 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, region8 _ 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, region8 _ 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, region8 _ 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, region8 _ 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, region8 _ 8 (by decide)]
  have e1 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 32#64 + 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat
      = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

/-! ## Reading a word of ENV -/

omit [XHost] in
theorem swFld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    _root_.ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

omit [XHost] in
theorem rdFld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w
      (BitVec.ofNat w.bits (fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [swFld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

/-- The access check of such a load. -/
theorem rdokFld {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N < 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

omit [XHost] in
theorem anyHere {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem anySkip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact anyHere

omit [XHost] in
theorem anyLast {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

omit [XHost] in
theorem anyChain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact anyHere

omit [XHost] in
theorem ofNat8_val {a c : Nat} (ha : a < 256) (hc : c < 256)
    (h : BitVec.ofNat 8 a = BitVec.ofNat 8 c) : a = c := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h2
  exact h2

omit [XHost] in
/-- The same test, not taken. -/
theorem ofNat8_ne {a c : Nat} (ha : a < 256) (hc : c < 256)
    (h : (BitVec.ofNat 8 a == BitVec.ofNat 8 c) = false) : a ≠ c := by
  intro he
  rw [he] at h
  simp at h

omit [XHost] in
/-- A 32-bit literal written to a 32-bit register, read back as 64 bits. -/
theorem zxOfNat32 {v : Nat} (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by lia)]

/-- A load the proof states itself, handed to the stepper as an assumption. -/
theorem wpSRd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

end

end Uw6

open Uw6

section Args

variable {st : Store}

open ConLecheX86.Prove.F5 in
/-- The accumulator of `Red.appArgsAccS` is a suffix of its answer. -/
theorem args_suffix : ∀ (h : Handle) (acc args : List Handle),
    Red.appArgsAccS st h acc = some args → ∃ pre, args = pre ++ acc := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args hargs
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hargs; cases hargs
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [Spine.appArgsAccS_app hv hf] at hargs
          obtain ⟨pre, hpre⟩ := ih f hf (a :: acc) args hargs
          exact ⟨pre ++ [a], by rw [hpre]; simp⟩
        · rw [Red.appArgsAccS, hv] at hargs
          simp only [hf, ite_false] at hargs
          cases hargs
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [Spine.appArgsAccS_other hv hna] at hargs
        exact ⟨[], by rw [← Option.some.inj hargs]; simp⟩

open ConLecheX86.Prove.F5 in
/-- The length of the argument list is the count `Red.numArgsS` makes, above the accumulator. -/
theorem args_num : ∀ (h : Handle) (acc : List Handle),
    (Red.appArgsAccS st h acc).map List.length = (Red.numArgsS st h 0).map (· + acc.length) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, Red.numArgsS, hv]; rfl
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [Spine.appArgsAccS_app hv hf, Spine.numArgsS_app hv hf, Spine.numArgsS_shift,
            ih f hf (a :: acc), Option.map_map]
          simp only [List.length_cons]
          congr 1
          funext y
          simp only [Function.comp_def]
          lia
        · rw [Red.appArgsAccS, Red.numArgsS, hv]
          simp only [hf, ite_false]
          rfl
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [Spine.appArgsAccS_other hv hna, Spine.numArgsS_other hv hna]
        simp

/-- The arguments of a spine exist whenever the count does, and have its length. -/
theorem args_of_num {h : Handle} {m : Nat} (hn : Red.numArgsS st h 0 = some m) :
    ∃ args, Red.appArgsAccS st h [] = some args ∧ args.length = m := by
  have h1 := args_num (st := st) h []
  rw [hn] at h1
  cases ha : Red.appArgsAccS st h [] with
  | none => rw [ha] at h1; cases h1
  | some args => exact ⟨args, rfl, by rw [ha] at h1; simpa using Option.some.inj h1⟩

/-- The count of a spine is the length of its argument list. -/
theorem num_of_args {h : Handle} {args : List Handle} (ha : Red.appArgsAccS st h [] = some args) :
    Red.numArgsS st h 0 = some args.length := by
  have h1 := args_num (st := st) h []
  rw [ha] at h1
  cases hn : Red.numArgsS st h 0 with
  | none => rw [hn] at h1; cases h1
  | some m => rw [hn] at h1; simpa using h1.symm

omit st in
/-- The element the model picks out of the argument list, from the suffix form. -/
theorem getD_mid (pre acc : List Handle) (a d : Handle) :
    (pre ++ a :: acc).getD pre.length d = a := by
  simp [List.getD_eq_getElem?_getD]

open ConLecheX86.Prove.F5 in
/-- **The argument the text takes is the argument the model takes.** The walk is at the node `cur`, `j`
f-steps below the spine's root, with the arguments of the nodes it passed in `acc` (that is what
`Red.appArgsAccS st cur acc = some args` records, `acc.length = j`); `cur` is an application node whose
argument is `a`. Then `a` is `args.getD (args.length - 1 - j) d` for every `d`, which is the model's pick
at `k = args.length` and this `j`. -/
theorem args_pick {cur : Handle} {acc args : List Handle} {f a : Handle} {j : Nat} {d : Handle}
    (hacc : Red.appArgsAccS st cur acc = some args) (hlen : acc.length = j)
    (hv : st.viewE? cur = some (.app f a)) (hf : f < cur) :
    args.getD (args.length - 1 - j) d = a := by
  rw [Spine.appArgsAccS_app hv hf] at hacc
  obtain ⟨pre, hpre⟩ := args_suffix (st := st) f (a :: acc) args hacc
  have hl : args.length = pre.length + (j + 1) := by
    rw [hpre]; simp [hlen]
  have : args.length - 1 - j = pre.length := by lia
  rw [this, hpre, getD_mid]

/-- The children of a live `lam` node are below it and live (`forall_kids2` of `Pw164Base`, for the λ node:
`lamProjH?`'s own step asks `b < h`). -/
theorem lam_kids (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.lam ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_lam_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decode (by rw [ht]; rfl), live_of_decode (by rw [hb]; rfl)⟩

/-- The children of a live const node: the name handle and the level-list handle, both below it. With
`live_facts`' `h < 2 ^ 32` this is what `ld_lo` asks of a const node's word `pack nh ush`, which is what
`prop_pw__uw_hd` reads with `movl 8(%r15,%rdi,8), %edi`. -/
theorem const_kids (hwf : st.WF) {h nh ush : Nat} (hv : st.viewE? h = some (.const nh ush)) :
    nh < h ∧ ush < h := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨en, eus, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨nh', ush', hv', h1, h2, -, -⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨h1, h2⟩

/-- **The name of a live const node is a live NAME node.** `prop_pw__uw_hd` reads the name word of that node
(`movl 16(%r15,%rdi,8), %eax`), and the environment view's reading of a name word (`EnvRep.word`, through
`findTableV_of_nw`) asks for exactly this. It comes from the store's own well-formedness: a const node
decodes, and decoding it decodes its name. -/
theorem const_name_node (hwf : st.WF) {h nh ush : Nat} (hv : st.viewE? h = some (.const nh ush)) :
    ∃ v, st.node? nh = some (.n v) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨en, eus, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨nh', ush', hv', -, -, hn, -⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at hv'
  cases hv'
  have hd : (st.decodeN nh).isSome := by rw [hn]; rfl
  have hne : st.viewN? nh ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- The index of a live `bvar` node is below `2 ^ 16` (`Store.WF.fits`, `Node.fits`): the text's 64-bit
compare of the index with the binder count is therefore the model's compare. -/
theorem bvar_lt (hwf : st.WF) {h j : Nat} (hv : st.viewE? h = some (.bvar j)) : j < 2 ^ 16 := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hf := hwf.fits h ent he
  rw [hn] at hf
  simpa [Node.fits] using hf

end Args

/-- A 32-bit value put into a register by a 32-bit write: its low half is itself. -/
theorem sw32 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_setWidth]
  lia

section LamProj

variable {σ : RState}

/-- One step of the λ walk, as the loop carries it. -/
theorem lp_step {v cur b t : Handle} {kk : Nat}
    (hinv : lamProjH? 0 v σ = lamProjH? kk cur σ)
    (hv : σ.store.viewE? cur = some (.lam t b)) (hb : b < cur) :
    lamProjH? 0 v σ = lamProjH? (kk + 1) b σ := hinv.trans (lp_lam hv hb)

end LamProj

section Step

variable {fe : EnvV} {σ : RState} {g : Except Stop (Option PropWhen × RState)}

end Step

section Outer

variable [XHost]

theorem exit_outer {ι ι' : Type} {C : Cuts ι} {C' : Cuts ι'} {post : MachineState → Prop} {n n' : Nat}
    (j : ι) {l : String} (hl : C.lab j = l) {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → C.pre j { s with dmem := m } ∧ C.mem j { s with dmem := m } m ∧
      C.meas j { s with dmem := m } < n) :
    ExitS (fun a s' => Runs a s' (C'.Tgt (C.Tgt post n) n')) (Kraken.Labels.label! l) s M := by
  intro m hm
  obtain ⟨h1, h2, h3⟩ := h m hm
  exact Runs.done (Or.inl (Or.inr ⟨j, by simp only [Cuts.addr, hl], ⟨h1, h2⟩, h3⟩))

end Outer

section Inner

variable [XHost] (W : KView) (nd : Nat) (x : KArgs (KView.withEnv W) HE) (t : MachineData)

/-- The cuts of one unwrap step. Every constructor carries `φc`, the value of `S_FUEL` at it: the slow find
(`prop_pw__uw_slow`, an `env_find` call) lowers it, so it is not the same at every inner label. -/
inductive ICut where
  /-- `prop_pw__uw_app` -/
  | app (cur : Handle) (c : Nat) (φc : Nat)
  /-- `prop_pw__uw_hd` -/
  | hd (hdh : Handle) (v : NodeE) (args : List Handle) (φc : Nat)
  /-- `prop_pw__uw_slow` -/
  | slw (hd c us : Handle) (args : List Handle) (φc : Nat)
  /-- `prop_pw__uw_found` -/
  | fnd (hd c us : Handle) (cst : CInfoH) (args : List Handle) (φc : Nat)
  /-- `prop_pw__uw_lp` -/
  | lp (vv : Handle) (args : List Handle) (cur : Handle) (kk : Nat) (φc : Nat)
  /-- `prop_pw__uw_lpe` -/
  | lpe (vv : Handle) (args : List Handle) (cur : Handle) (v : NodeE) (kk : Nat) (φc : Nat)
  /-- `prop_pw__uw_j` -/
  | jw (cur : Handle) (acc args : List Handle) (i jj : Nat) (φc : Nat)
  /-- `prop_pw__uw_take` -/
  | take (d fn a : Handle) (φc : Nat)

/-- The phase scale of the inner measure (handles and counts are below `2 ^ 32`). -/
def iph : Nat := 17179869184

end Inner

/-! ## The regions of the inner table -/

section Regions

variable [XHost] (W : KView)

end Regions

end ConLecheX86.Prove.F7.Pw164
