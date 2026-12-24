import ConLecheX86.Plain.F2.Prove.F1.PsLines2Pre
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Mem
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.F1.ApplyStepsWalk02

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win adr)
open ConLecheX86.Prove.F1.PsStr (FastOk)
open ConLecheX86.Prove.F1.Canon
open _root_.ConLecheX86.Hand.Prove.F1.PsLinesPredict (HitN)
open ConLeche.Json (NumberText)
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

theorem gNorm_ie (g : Rd) : (gNorm g).ie = g.ie ∧ (gNorm g).off = g.off ∧ (gNorm g).fn = g.fn := by
  unfold gNorm; split <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The images of names -/

/-- What the reader knows of the images of names inside a line: `M` names stand, `r10` is the offset the code uses for the last name's
image. -/
structure NmCtx (L : List (BitVec 8)) (M : Nat) (m : IdImg) (nimg pimg : BitVec 64) (noff pnam : BitVec 32) (r10 : BitVec 64) : Prop where
  /-- a window equal to the last name's image: the last name's id stands there, and the kept handle is its handle -/
  last : ∃ n : Nat, 2 ≤ n ∧ n ≤ 8 ∧ r10 = BitVec.ofNat 64 n - 8#64 ∧ ∀ (o : Nat) (_ : 6 ≤ o) (hL : o + 9 ≤ L.length),
    L[o - 1]'(by omega) = 0x3A#8 → L[o - 6]'(by omega) ≠ 0#8 → win L (o + n - 8) = pimg →
      1 ≤ M ∧ HitN (L.drop o) n (M - 1) ∧ pnam = nmAt m (M - 1)
  /-- the next pair of images -/
  next : ∀ r', nextName nimg = some r' → NameSt (M + 1) r' nimg noff

theorem sext_name {n : Nat} (h2 : 2 ≤ n) (h8 : n ≤ 8) :
    BitVec.signExtend 64 (BitVec.ofInt 32 ((n : Int) - 8)) = BitVec.ofNat 64 n - 8#64 := by
  have h : ∀ n : Nat, n < 9 → 2 ≤ n → BitVec.signExtend 64 (BitVec.ofInt 32 ((n : Int) - 8)) = BitVec.ofNat 64 n - 8#64 := by
    decide
  exact h n (by omega) h2

/-- Between two lines. -/
theorem NmCtx.of_state {L : List (BitVec 8)} {M : Nat} {m : IdImg} {nimg pimg : BitVec 64} {noff pnam : BitVec 32}
    (h : NameSt M nimg pimg noff) (hp : pimg ≠ 0#64 → 0 < M ∧ pnam = nmAt m (M - 1)) :
    NmCtx L M m nimg pimg noff pnam (noff.signExtend 64) where
  last := by
    obtain ⟨n, h2, h8, ho, hs⟩ := h.sound
    refine ⟨n, h2, h8, by rw [ho, sext_name h2 h8], ?_⟩
    intro o h6 hL hc hz hw
    obtain ⟨h1, hhit⟩ := (hs L o h6 hL hc hz).2 hw
    exact ⟨h1, hhit, (hp (hw ▸ HitN_win_ne hhit (by omega) hL)).2⟩
  next := by
    intro r' hr
    cases h with
    | none hi hl ho => rw [ho]; exact NameSt.step_none hi hr
    | live n h3 h8 ho hd hM hl => rw [ho]; exact NameSt.step h3 h8 hd hr

/-- Without an image of the last name and with the offset -6: the window would begin with a byte that is not 0. -/
theorem NmCtx.last_none {L : List (BitVec 8)} {M : Nat} {m : IdImg} {pnam : BitVec 32} :
    ∃ n : Nat, 2 ≤ n ∧ n ≤ 8 ∧ (-6#64 : BitVec 64) = BitVec.ofNat 64 n - 8#64 ∧ ∀ (o : Nat) (_ : 6 ≤ o) (hL : o + 9 ≤ L.length),
      L[o - 1]'(by omega) = 0x3A#8 → L[o - 6]'(by omega) ≠ 0#8 → win L (o + n - 8) = 0#64 →
        1 ≤ M ∧ HitN (L.drop o) n (M - 1) ∧ pnam = nmAt m (M - 1) := by
  refine ⟨2, by decide, by decide, by decide, ?_⟩
  intro o h6 hL _ hz hw
  exfalso
  have h0 : byteAt (win L (o + 2 - 8)) 0 = (L[o + 2 - 8 + 0]'(by omega)).toNat := byteAt_win (by decide) (by omega)
  have e : L[o + 2 - 8 + 0]'(by omega) = L[o - 6]'(by omega) := by congr 1
  rw [hw, e] at h0
  exact hz (BitVec.eq_of_toNat_eq (h0.symm.trans (by decide)))

/-- Behind the id `M` just read at `o` with 3 to 8 digits. -/
theorem NmCtx.learn {L : List (BitVec 8)} {M n o : Nat} {m : IdImg} {pnam : BitVec 32} (h3 : 3 ≤ n) (h8 : n ≤ 8)
    (hd : Due n M (win L (o + n - 8))) :
    NmCtx L M m (win L (o + n - 8)) 0#64 (BitVec.ofInt 32 ((n : Int) - 8)) pnam (-6#64) :=
  ⟨NmCtx.last_none, fun _ hr => NameSt.step h3 h8 hd hr⟩

/-- Behind an id of fewer or more digits. -/
theorem NmCtx.long {L : List (BitVec 8)} {M : Nat} {m : IdImg} {pnam : BitVec 32} :
    NmCtx L M m 0#64 0#64 (BitVec.ofInt 32 (-6)) pnam (-6#64) :=
  ⟨NmCtx.last_none, fun _ hr => NameSt.step_none (by decide) hr⟩

variable {V : Tables2} {W : RestView} [XHost]

/-! ## The cut table -/

abbrev Kd := Option (List UInt8 × Nat)

/-- The text up to the prefix's id. -/
def kdPre (sI : List UInt8) : Kd → List UInt8
  | none => kIn ++ sI ++ kStrPre
  | some (sK, _) => kIn ++ sI ++ kNumI ++ sK ++ kPre

/-- The number of a numbered name stands in `rsi`. -/
def KdOK (s : MachineData) : Kd → Prop
  | none => True
  | some (sK, K) => NumberText sK (K : Int) ∧ K < 10 ^ 19 ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 K

omit [XHost] in
theorem KdOK.fr {s s' : MachineData} {kd : Kd} (h : KdOK s kd) (hs : s'.regs.rsi = s.regs.rsi) : KdOK s' kd := by
  cases kd with
  | none => trivial
  | some z => exact ⟨h.1, h.2.1, by rw [hs]; exact h.2.2⟩

/-- The label of a cut of the two kinds. -/
def kdLab (kd : Kd) (a b : String) : String := match kd with | none => a | some _ => b

structure NmMade (room : Room) (x : LsArgs V (withTab W)) (S : BitVec 64) (j : Nat) (p : PState) (q : PImg V (withTab W)) (r : NameRec) (h : Handle)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) : Prop where
  step : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = .ok { p with st := st', names := p.names.push h }
  entry : nameEntryMkF2 p p.names.size r = .ok { p with st := st', names := p.names.push h }
  ext : Store.Ext p.st st'
  img : StoreImgOK2 st' img'
  vok : V.ok st' img' vi'
  vacc : V.acc S vi'
  dec : (st'.decodeN h).isSome
  grow : Grow2 q.img img'

inductive NCut (V : Tables2) where
  | nm
  | rd
  | rdv
  | known (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8)
  | num (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8)
  | ival (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8)
  | tab (kd : Kd) (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8)
  | miss (kd : Kd) (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8)
  | pval (kd : Kd) (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8)
  | pre (kd : Kd) (g : Rd) (r10 : BitVec 64) (J : Nat) (sI sP : List UInt8) (P : Nat)
  | scan (g : Rd) (r10 : BitVec 64) (J : Nat) (sI sP : List UInt8) (P m : Nat)
  | strEnd (g : Rd) (r10 : BitVec 64) (J : Nat) (sI sP : List UInt8) (P m n : Nat)
  | made (g : Rd) (r : NameRec) (h : Handle) (st' : Store) (img' : StoreImg2) (vi' : V.Img)

/-- What holds inside the name line `j` once its id is known; the line counter is the line's own. -/
def NmIn (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (r10 : BitVec 64) (sI : List UInt8) (s : MachineData) : Prop :=
  LoopRegs LG room dc x t j p q (gNorm g) s ∧ j < x.ls.length ∧ NumberText sI (p.names.size : Int) ∧
    NmCtx x.L p.names.size q.ids g.nimg g.pimg g.noff g.pnam r10 ∧ s.regs.r10.toBitVec = r10 ∧ LoopCnt x j q g

/-- The cut table of the name line `j`. -/
def ncuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) : Cuts (NCut V) where
  lab
    | .nm => "ps_plain__nm"
    | .rd => "ps_plain__nm_read"
    | .rdv => "ps_plain__nm_rd_val"
    | .known .. => "ps_plain__nm_known"
    | .num .. => "ps_plain__nm_num"
    | .ival .. => "ps_plain__nn_i_val"
    | .tab kd .. => kdLab kd "ps_plain__ns_tab" "ps_plain__nn_tab"
    | .miss kd .. => kdLab kd "ps_plain__ns_miss" "ps_plain__nn_miss"
    | .pval kd .. => kdLab kd "ps_plain__ns_rd_val" "ps_plain__nn_rd_val"
    | .pre kd .. => kdLab kd "ps_plain__ns_pre" "ps_plain__nn_pre"
    | .scan .. => "ps_plain__ns_scan"
    | .strEnd .. => "ps_plain__ns_stop"
    | .made .. => "ps_plain__nm_made"
  pre
    | .nm => fun s => LoopRegs LG room dc x t j p q g0 s ∧ j < x.ls.length ∧ (D x j).take 4 = nmHead
    | .rd => fun s => LoopRegs LG room dc x t j p q g0 s ∧ j < x.ls.length ∧ Pre x j 6 kIn
    | .rdv => fun s => LoopRegs LG room dc x t j p q g0 s ∧ j < x.ls.length ∧ Pre x j 6 kIn ∧
        NumRes (fldA x j 6) s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ s.regs.rdi.toBitVec = (fldA x j 6).p
    | .known g r10 J sI => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ Pre x j J (kIn ++ sI) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J)
    | .num g r10 J sI => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ Pre x j J (kIn ++ sI) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) ∧ s.regs.rax.toBitVec = win x.L (off x.ls j + J)
    | .ival g r10 J sI => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ Pre x j J (kIn ++ sI ++ kNumI) ∧
        NumRes (fldA x j J) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .tab kd g r10 J sI => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ KdOK s kd ∧ Pre x j J (kdPre sI kd) ∧
        s.regs.rdi.toBitVec = (fldA x j J).p
    | .miss kd g r10 J sI => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ KdOK s kd ∧ Pre x j J (kdPre sI kd) ∧
        s.regs.rdi.toBitVec = (fldA x j J).p ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (slot 10 (win x.L (off x.ls j + J)))
    | .pval kd g r10 J sI => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ KdOK s kd ∧ Pre x j J (kdPre sI kd) ∧
        s.regs.rdi.toBitVec = (fldA x j J).p ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (slot 10 (win x.L (off x.ls j + J))) ∧
        NumRes (fldA x j J) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .pre kd g r10 J sI sP P => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ KdOK s kd ∧ Pre x j J (kdPre sI kd ++ sP) ∧
        NumberText sP (P : Int) ∧ P < p.names.size ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) ∧
        s.regs.r8.toBitVec = (nmAt q.ids P).setWidth 64
    | .scan g r10 J sI sP P m => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ Pre x j J (kdPre sI none ++ sP ++ kStrStr) ∧
        NumberText sP (P : Int) ∧ P < p.names.size ∧ s.regs.r8.toBitVec = (nmAt q.ids P).setWidth 64 ∧
        s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (J + m)) ∧ FastOk (x.L.drop (off x.ls j + J)) m ∧
        (∃ hj : j < x.ls.length, J + m ≤ (x.ls[j]'hj).length) ∧ 0x0A#8 ∉ (x.L.drop (off x.ls j + J)).take m
    | .strEnd g r10 J sI sP P m n => fun s => NmIn LG room dc x t j p q g r10 sI s ∧ Pre x j J (kdPre sI none ++ sP ++ kStrStr) ∧
        NumberText sP (P : Int) ∧ P < p.names.size ∧ s.regs.r8.toBitVec = (nmAt q.ids P).setWidth 64 ∧
        s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (J + m)) ∧ FastOk (x.L.drop (off x.ls j + J)) (m + n) ∧
        (∃ hj : j < x.ls.length, J + (m + n) ≤ (x.ls[j]'hj).length) ∧ 0x0A#8 ∉ (x.L.drop (off x.ls j + J)).take (m + n) ∧
        n < 8 ∧ ∃ B, s.regs.rcx.toBitVec.toNat = 2 ^ (8 * n) * (128 + 256 * B)
    | .made g r h st' img' vi' => fun s => LoopCore LG room dc x t j p q (gNorm g) s ∧ j < x.ls.length ∧
        PredSt p.exprs.size s.regs.r12.toBitVec s.regs.r13.toBitVec g.off g.ie g.fn ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) ∧ (s.regs.r12.toBitVec ≠ 0#64 → 0 < p.exprs.size ∧ g.last = exAt q.ids (p.exprs.size - 1)) ∧
        q.ids.nn < q.ids.cap ∧ (∀ r', nextName g.nimg = some r' → NameSt (p.names.size + 1) r' g.nimg g.noff) ∧
        NmMade room x t.regs.r14.toBitVec j p q r h st' img' vi' ∧ s.regs.rax.toBitVec.toNat = h ∧
        CntOK x.ls (j + 1) img'.top img'.limit (img'.tapp.limit - img'.tapp.count) q.ids.ne q.ids.cap g.cnt
  mem
    | .nm | .rd | .rdv => fun s => Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec)
    | .known g .. | .num g .. | .ival g .. | .tab _ g .. | .miss _ g .. | .pval _ g .. | .pre _ g .. | .scan g .. | .strEnd g .. =>
        fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
    | .made g _ _ _ img' vi' => fun s => Satisfies (LoopMem dc x R ra t { q with img := img', vi := vi' } g s.regs.rsp.toBitVec)
  meas
    | .nm => fun _ => 2 ^ 64 + 10
    | .rd => fun _ => 2 ^ 64 + 9
    | .rdv => fun _ => 2 ^ 64 + 8
    | .known .. => fun _ => 2 ^ 64 + 7
    | .num .. => fun _ => 2 ^ 64 + 6
    | .ival .. => fun _ => 2 ^ 64 + 5
    | .tab .. => fun _ => 2 ^ 64 + 4
    | .miss .. => fun _ => 2 ^ 64 + 3
    | .pval .. => fun _ => 2 ^ 64 + 2
    | .pre .. => fun _ => 2 ^ 64 + 1
    | .scan _ _ _ _ _ _ m => fun _ => 1 + (x.L.length - m)
    | .strEnd .. => fun _ => 1
    | .made .. => fun _ => 0

/-- A run from `ps_plain__gen` with the line's own state reaches `T`; the pair of images may be a half one. -/
def GenN (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (s : MachineData), LoopRegs LG room dc x t j p q (gNorm g) s → j < x.ls.length →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__gen") s T

/-- What `Fr` keeps is enough inside a name line. -/
theorem NmIn.fr {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {r10 : BitVec 64} {sI : List UInt8} {s s' : MachineData}
    (h : NmIn LG room dc x t j p q g r10 sI s) (hf : ConLecheX86.Hand.Prove.F1.PsLinesCopy.Fr s s') :
    NmIn LG room dc x t j p q g r10 sI s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.fr hf, h2, h3, h4, by rw [hf.2.2.2.2.2.2.2.1]; exact h5, h6⟩

/-- Inside a name line at a state whose scratch registers but `r10` changed. -/
theorem NmIn.same {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {r10 : BitVec 64} {sI : List UInt8} {s s' : MachineData}
    (h : NmIn LG room dc x t j p q g r10 sI s) (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp)
    (hbx : s'.regs.rbx = s.regs.rbx) (h11 : s'.regs.r11 = s.regs.r11) (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13 = s.regs.r13) (h10 : s'.regs.r10 = s.regs.r10) : NmIn LG room dc x t j p q g r10 sI s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.same hrsp h14 h15 hdf hk hbp hbx h11 h12 h13, h2, h3, h4, by rw [h10]; exact h5, h6⟩

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
