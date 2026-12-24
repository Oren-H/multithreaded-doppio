import ConLecheX86.F2.Prove.Walk.LrC
import ConLecheX86.F2.Prove.Walk.LrCode
import ConLecheX86.F2.Prove.Walk.Shut0
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (frame3 frame5 binNode mkB)

open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The places of a child: function and argument; type and body of a binder; type, value and body of a `let`; the structure
of a projection. -/
inductive Site | f | a | t | b | u | v | w | x

/-- The bytes below the return cell at a place. -/
def Site.depth : Site → Nat
  | .f | .a => 24
  | _ => 40

/-- A child at its place. -/
structure Kd where
  c : Nat
  d : Nat
  E : Expr
  rb : BitVec 64
  w0 : BitVec 64
  w1 : BitVec 64

variable {V : Tables2} {Λ : LvSide}

/-- The walk of a child. -/
noncomputable abbrev kidF (x : LrArgs V Λ) (c : Handle) (d : Nat) : Store → Option (Handle × Store) :=
  kid Λ.ks Λ.us x.args x.vs.length x.k c d

/-- The visited node and its depth. -/
abbrev hOf (t : MachineData) : Handle := t.regs.rdi.toBitVec.toNat
abbrev dOf (t : MachineData) : Nat := t.regs.rbp.toBitVec.toNat

/-- A child asked before: its answer from `st` to `st1`, which stands at `st2` and decodes there. -/
def Asked (x : LrArgs V Λ) (c : Handle) (d : Nat) (st st1 st2 : Store) (r : Handle) : Prop :=
  kidF x c d st = some (r, st1) ∧ Fix (kidF x c d) st2 r ∧ (st2.decodeE r).isSome

/-- **What is known at a place** before its child is asked, at the stage's store `st`: the node, the children before. -/
def Done (x : LrArgs V Λ) (t : MachineData) (st : Store) (κ : Kd) : Site → Prop
  | .f => ∃ a, x.st.viewE? (hOf t) = some (.app κ.c a) ∧ κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t ∧ st = x.st
  | .a => ∃ f f', x.st.viewE? (hOf t) = some (.app f κ.c) ∧ κ.rb.toNat = f' ∧ κ.d = dOf t ∧ Asked x f (dOf t) x.st st st f'
  | .t => ∃ lam b, x.st.viewE? (hOf t) = some (binNode lam κ.c b) ∧ κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t ∧
      dOf t + 1 < satLbr ∧ st = x.st
  | .b => ∃ lam ty ty', x.st.viewE? (hOf t) = some (binNode lam ty κ.c) ∧ κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t + 1 ∧
      dOf t + 1 < satLbr ∧ (κ.w0.setWidth 32).toNat = ty' ∧ Asked x ty (dOf t) x.st st st ty'
  | .u => ∃ v b, x.st.viewE? (hOf t) = some (.letE κ.c v b) ∧ κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t ∧
      dOf t + 1 < satLbr ∧ st = x.st
  | .v => ∃ u b u', x.st.viewE? (hOf t) = some (.letE u κ.c b) ∧ κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t ∧
      dOf t + 1 < satLbr ∧ (κ.w0.setWidth 32).toNat = u' ∧ Asked x u (dOf t) x.st st st u'
  | .w => ∃ u v u' v' st1, x.st.viewE? (hOf t) = some (.letE u v κ.c) ∧ κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t + 1 ∧
      dOf t + 1 < satLbr ∧ (κ.w0.setWidth 32).toNat = u' ∧ ((κ.w0 >>> 32).setWidth 32).toNat = v' ∧ Asked x u (dOf t) x.st st1 st u' ∧
      Asked x v (dOf t) st1 st st v'
  | .x => ∃ sn i, x.st.viewE? (hOf t) = some (.proj sn i κ.c) ∧ κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t ∧ st = x.st

open ConLecheX86.F2.Prove.F5.HLB (kids_of_decodeE) in
/-- **The child at a place names no variable beyond the values**, for its parent does not. -/
theorem kid_fits {x : LrArgs V Λ} {t : MachineData} {n : Nat} (hE : x.st.decodeE (hOf t) = some x.E) (hb : x.E.looseBVarsBounded (dOf t + n) = true)
    {st : Store} {κ : Kd} {σ : Site} (hD : Done x t st κ σ) {st' : Store} (hx : Ext x.st st') (hdec : st'.decodeE κ.c = some κ.E) :
    κ.E.looseBVarsBounded (κ.d + n) = true := by
  have same : ∀ {v : NodeE}, x.st.viewE? (hOf t) = some v → GoN.KidS v κ.c → (x.st.decodeE κ.c).isSome → κ.d = dOf t → κ.E.looseBVarsBounded (κ.d + n) = true := by
    intro v hv hk hs hd
    obtain ⟨Ec, hEc⟩ := Option.isSome_iff_exists.mp hs
    have h1 := decodeE_ext hx hEc
    rw [hdec] at h1; cases h1
    rw [hd]; exact GoN.kid_boundS hE hv hk hEc hb
  have next : ∀ {v : NodeE}, x.st.viewE? (hOf t) = some v → GoM.Kid v κ.c → (x.st.decodeE κ.c).isSome → κ.d = dOf t + 1 → κ.E.looseBVarsBounded (κ.d + n) = true := by
    intro v hv hk hs hd
    obtain ⟨Ec, hEc⟩ := Option.isSome_iff_exists.mp hs
    have h1 := decodeE_ext hx hEc
    rw [hdec] at h1; cases h1
    rw [hd, show dOf t + 1 + n = dOf t + n + 1 by omega]; exact GoN.kid_bound hE hv hk hEc hb
  have hs : (x.st.decodeE (hOf t)).isSome := by rw [hE]; rfl
  cases σ with
  | f => obtain ⟨a, hv, -, hd, -⟩ := hD; exact same hv (Or.inl rfl) (kids_of_decodeE hs hv).2.2.1 hd
  | a => obtain ⟨f, f', hv, -, hd, -⟩ := hD; exact same hv (Or.inr rfl) (kids_of_decodeE hs hv).2.2.2 hd
  | t =>
    obtain ⟨lam, b, hv, -, hd, -⟩ := hD
    cases lam <;> exact same hv (Or.inl rfl) (kids_of_decodeE hs hv).2.2.1 hd
  | b =>
    obtain ⟨lam, ty, ty', hv, -, hd, -⟩ := hD
    cases lam <;> exact next hv (Or.inr rfl) (kids_of_decodeE hs hv).2.2.2 hd
  | u => obtain ⟨v, b, hv, -, hd, -⟩ := hD; exact same hv (Or.inl rfl) (kids_of_decodeE hs hv).2.2.2.1 hd
  | v => obtain ⟨u, b, u', hv, -, hd, -⟩ := hD; exact same hv (Or.inr (Or.inl rfl)) (kids_of_decodeE hs hv).2.2.2.2.1 hd
  | w => obtain ⟨u, v, u', v', st1, hv, -, hd, -⟩ := hD; exact next hv (Or.inr (Or.inr rfl)) (kids_of_decodeE hs hv).2.2.2.2.2 hd
  | x => obtain ⟨sn, i, hv, -, hd, -⟩ := hD; exact same hv rfl (kids_of_decodeE hs hv).2.2 hd

/-- **What a child's answer is** at a join: from the stage's store `st` before it to the stage `c`. -/
structure Ans (x : LrArgs V Λ) (B S : BitVec 64) (κ : Kd) (st : Store) (c : LSt V Λ) (r : Handle) : Prop where
  wf : st.WF2
  run : kidF x κ.c κ.d st = some (r, c.st)
  fix : Fix (kidF x κ.c κ.d) c.st r
  dec : (c.st.decodeE r).isSome
  ext : Ext st c.st
  ok : LOK x B S c

/-- The memo key of the visit and its place in the table, an offset. -/
abbrev keyL (x : LrArgs V Λ) (t : MachineData) : BitVec 64 := keyN (hOf t) (dOf t) x.gen.toNat
abbrev slotL (x : LrArgs V Λ) (t : MachineData) : BitVec 64 := BitVec.ofNat 64 (16 * slotN (keyL x t))

/-- The registers inside an arm, `j` bytes below the return cell. -/
def InL (x : LrArgs V Λ) (t s : MachineData) (j : Nat) (bx : BitVec 64) (d : Nat) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 j ∧ s.regs.rbx.toBitVec = bx ∧
    s.regs.rbp.toBitVec.toNat = d ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13.toBitVec = keyN 0 d x.gen.toNat ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The frame at a place. -/
def frameL (x : LrArgs V Λ) (t : MachineData) (ra : Int64) (dd : Nat) (κ : Kd) (j : Nat) : SepProp :=
  if j = 24 then frame3 t.regs.rsp.toBitVec ra.toBitVec (keyL x t) (slotL x t) t.regs.rbx.toBitVec dd
  else frame5 t.regs.rsp.toBitVec ra.toBitVec (keyL x t) (slotL x t) t.regs.rbx.toBitVec κ.w1 κ.w0 dd

inductive Cut (V : Tables2) (Λ : LvSide)
  | entry
  | miss
  | kn (σ : Site) (κ : Kd) (c : LSt V Λ)
  | kl (σ : Site) (κ : Kd) (c : LSt V Λ)
  | kw (σ : Site) (κ : Kd) (st : Store) (c : LSt V Λ) (r : Handle)
  | notapp
  | proj (sn i e : Nat) (w0 w1 : BitVec 64)
  | letE (u v b : Nat) (w0 w1 : BitVec 64)
  | ntab (c : LSt V Λ) (f' a' : Nat)
  | out (c : LSt V Λ) (r : Nat)

variable [XHost]

noncomputable def cuts (V : Tables2) (Λ : LvSide) (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V Λ) where
  lab
    | .entry => "inst_lr_go" | .miss => "inst_lr_go__miss" | .notapp => "inst_lr_go__notapp"
    | .proj .. => "inst_lr_go__proj" | .letE .. => "inst_lr_go__let" | .ntab .. => "inst_lr_go__ntab"
    | .out .. => "inst_lr_go__out"
    | .kn .f .. => "inst_lr_go__fn" | .kn .a .. => "inst_lr_go__an" | .kn .t .. => "inst_lr_go__tn" | .kn .b .. => "inst_lr_go__bn"
    | .kn .u .. => "inst_lr_go__un" | .kn .v .. => "inst_lr_go__vn" | .kn .w .. => "inst_lr_go__wn" | .kn .x .. => "inst_lr_go__xn"
    | .kl .f .. => "inst_lr_go__fl" | .kl .a .. => "inst_lr_go__al" | .kl .t .. => "inst_lr_go__tl" | .kl .b .. => "inst_lr_go__bl"
    | .kl .u .. => "inst_lr_go__ul" | .kl .v .. => "inst_lr_go__vl" | .kl .w .. => "inst_lr_go__wl" | .kl .x .. => "inst_lr_go__xl"
    | .kw .f .. => "inst_lr_go__fw" | .kw .a .. => "inst_lr_go__app" | .kw .t .. => "inst_lr_go__tw" | .kw .b .. => "inst_lr_go__bw"
    | .kw .u .. => "inst_lr_go__uw" | .kw .v .. => "inst_lr_go__vw" | .kw .w .. => "inst_lr_go__ww" | .kw .x .. => "inst_lr_go__xw"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        s.regs.rdi = t.regs.rdi
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rdx.toBitVec = keyL x t ∧ s.regs.rcx.toBitVec = slotL x t
    | .kn σ κ c => fun s => InL x t s σ.depth κ.rb κ.d ∧ s.regs.rdi.toBitVec.toNat = κ.c ∧ Done x t c.st κ σ ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∧ c.st.decodeE κ.c = some κ.E ∧ c.st.hasLP κ.c = false
    | .kl σ κ c => fun s => InL x t s σ.depth κ.rb κ.d ∧ s.regs.rdi.toBitVec.toNat = κ.c ∧ Done x t c.st κ σ ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∧ c.st.decodeE κ.c = some κ.E ∧ c.st.hasLP κ.c = true ∧
        lbrCut c.st κ.c κ.d = true
    | .kw σ κ st c r => fun s => InL x t s σ.depth κ.rb κ.d ∧ s.regs.rax.toBitVec.toNat = r ∧ Done x t st κ σ ∧
        Ans x t.regs.r15.toBitVec t.regs.r14.toBitVec κ st c r
    | .notapp => fun s => InL x t s 24 t.regs.rdi.toBitVec (dOf t) ∧
        ∀ f a, x.st.viewE? (hOf t) ≠ some (.app f a)
    | .proj sn i e _ _ => fun s => InL x t s 40 t.regs.rdi.toBitVec (dOf t) ∧
        x.st.viewE? (hOf t) = some (.proj sn i e)
    | .letE u v b _ _ => fun s => InL x t s 40 t.regs.rdi.toBitVec (dOf t) ∧ dOf t + 1 < satLbr ∧
        x.st.viewE? (hOf t) = some (.letE u v b)
    | .ntab c f' a' => fun s => InL x t s 24 (BitVec.ofNat 64 f') (dOf t) ∧ s.regs.r9.toBitVec = pack f' a' ∧
        c.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → st3.WF2 → Ext c.st st3 →
          go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st = some (r, st3) ∧
            Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) st3 r) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c
    | .out c r => fun s => InL x t s 24 s.regs.rbx.toBitVec (dOf t) ∧ s.regs.rax.toBitVec.toNat = r ∧
        go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st = some (r, c.st) ∧
        Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) c.st r ∧ (c.st.decodeE r).isSome ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c
  mem
    | .entry | .miss => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R))
    | .kn σ κ c | .kl σ κ c | .kw σ κ _ c _ => fun _ => Satisfies (frameL x t ra dd κ σ.depth ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
    | .notapp => fun _ => Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R))
    | .proj _ _ _ w0 w1 | .letE _ _ _ w0 w1 => fun _ => Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, w0, w1⟩ 40 ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R))
    | .ntab c _ _ | .out c _ => fun _ => Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
  meas
    | .entry => fun _ => 60 | .miss => fun _ => 59 | .notapp => fun _ => 58 | .proj .. => fun _ => 57
    | .letE .. => fun _ => 56
    | .kn .f .. | .kl .f .. => fun _ => 40 | .kw .f .. => fun _ => 39 | .kn .a .. | .kl .a .. => fun _ => 38
    | .kw .a .. => fun _ => 37 | .ntab .. => fun _ => 36
    | .kn .t .. | .kl .t .. => fun _ => 30 | .kw .t .. => fun _ => 29 | .kn .b .. | .kl .b .. => fun _ => 28
    | .kw .b .. => fun _ => 27
    | .kn .u .. | .kl .u .. => fun _ => 26 | .kw .u .. => fun _ => 25 | .kn .v .. | .kl .v .. => fun _ => 24
    | .kw .v .. => fun _ => 23 | .kn .w .. | .kl .w .. => fun _ => 22 | .kw .w .. => fun _ => 21
    | .kn .x .. | .kl .x .. => fun _ => 20 | .kw .x .. => fun _ => 19
    | .out .. => fun _ => 1

/-- The contract's outcome. -/
abbrev PostL (V : Tables2) (Λ : LvSide) (dm dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) :
    MachineState → Prop :=
  (lrGoC V Λ dm dd).Outcome dd x R ra t

end ConLecheX86.F2.Prove.Walk.Lr
