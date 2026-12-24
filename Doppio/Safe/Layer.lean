module

public import Doppio.Headline.Proof
public import Doppio.Headline.Safety
public import Doppio.Safe.Whole
public import Doppio.Safe.Process
import all Doppio.Start.Text

open Kraken.X64

public section

namespace Doppio

open Kraken (Labels WellFormedLayout)
open Doppio.Bytes Doppio.Machine
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open ConLecheX86.Start.Safe (Sets ReadingA ArgsA start_safe blockIn_of_lt)
open X86WP.Heap

/-! ## Parts that hold no instruction -/

/-- A part with no instruction ends as many bytes after its beginning as its data directives take. -/
theorem walk_data {L : Labels} {s : Section} : ∀ {ds : Program} {o o' : Nat},
    (∀ d ∈ ds, isInstrDir d = false) → @walk L s o ds = some o' → o' = o + (ds.map minSize).sum
  | [], o, o', _, h => by simpa using (Option.some.inj h).symm
  | d :: ds, o, o', hd, h => by
    obtain ⟨o1, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (@Bytes.step L s o d).bind _ = some o' from h)
    have ih := walk_data (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')) h2
    rw [List.map_cons, List.sum_cons]
    cases d with
    | label l => obtain ⟨rfl, -⟩ := @step_label L s _ _ _ h1; rw [ih]; show _ = _ + (0 + _); omega
    | byteArray arr => obtain ⟨rfl, -⟩ := @step_byteArray L s _ _ _ h1; rw [ih]; show _ = _ + (arr.size + _); omega
    | word n e => obtain ⟨rfl, -⟩ := @step_word L s _ _ _ _ h1; rw [ih]; show _ = _ + (n + _); omega
    | instr i => exact nomatch hd _ List.mem_cons_self
    | align _ _ => exact nomatch h1
    | nop _ => exact nomatch h1
    | nops _ => exact nomatch h1

/-- **The bytes of the image of a placed part's data directives are bytes of the part.** -/
theorem imageAt_part {L LL : Labels} {prog : Program} [W : WellFormedLayout prog] {p : Part} {K : Nat}
    (hK : PartAt L prog W.toLayout p K) (hfit : p.s.addr + p.o' < 2 ^ 64) {x : Nat}
    (h : @V2.ImageAt LL (fun i => prog.toExecutable.addrOf (K + i)) p.ds x) :
    p.s.addr + p.o ≤ x ∧ x < p.s.addr + p.o' := by
  obtain ⟨i, d, hd, hx⟩ := h
  have hlt : i < p.ds.length := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨oi, oi', h1, h2, h3⟩ := @walk_at L p.s _ _ _ hK.seg.holds _ _ hd
  have haddr : prog.toExecutable.addrOf (K + i) = p.s.at oi := hK.seg.addr hK.addr (Nat.le_of_lt hlt) h1
  have hlo : p.o ≤ oi := @walk_le L p.s _ _ _ h1
  have hhi : oi' ≤ p.o' := by
    obtain ⟨o₂, h4, h5⟩ := @walk_take L p.s _ _ _ hK.seg.holds (i + 1)
    obtain rfl : o₂ = oi' := Option.some.inj (h4.symm.trans h3)
    exact @walk_le L p.s _ _ _ h5
  have hstep := @step_le L p.s _ _ _ h2
  have hx' : V2.InBlock (p.s.at oi).toBitVec (@dirImage LL d (p.s.at oi)).length x := by
    have hx0 : V2.InBlock (prog.toExecutable.addrOf (K + i)).toBitVec
        (@dirImage LL d (prog.toExecutable.addrOf (K + i))).length x := hx
    rw [haddr] at hx0
    exact hx0
  have hlen : (@dirImage LL d (p.s.at oi)).length ≤ oi' - oi := by
    cases d with
    | label l => exact Nat.zero_le _
    | instr i => exact Nat.zero_le _
    | byteArray arr =>
      obtain ⟨rfl, -⟩ := @step_byteArray L p.s _ _ _ h2
      show (arr.data.toList.map (·.toBitVec)).length ≤ _
      rw [List.length_map, Array.length_toList]
      show arr.size ≤ _
      omega
    | word n e =>
      obtain ⟨rfl, -⟩ := @step_word L p.s _ _ _ _ h2
      show ((Int.toBytes n _).map (·.toBitVec)).length ≤ _
      rw [List.length_map, Int.toBytes_length]
      omega
    | align _ _ => exact nomatch h2
    | nop _ => exact nomatch h2
    | nops _ => exact nomatch h2
  obtain ⟨j, hj, rfl⟩ := hx'
  have e : (p.s.at oi).toBitVec.toNat = p.s.addr + oi := at_toNat (by omega)
  rw [e, Nat.mod_eq_of_lt (by omega)]
  omega

namespace Layer

variable {f : File} {code ro : Program} (Λ : Layer f code ro)
  (C : Chain Λ.labels f.sections Λ.pStart Λ.rest)

/-! ## The texts that the start code prints -/

/-- The tables of the start code hold no instruction. -/
theorem startRo_data : ∀ d ∈ Start.rodata, isInstrDir d = false := no_instr start_ro_data

/-- **A label of the start code's tables, with `n` bytes of data from it on, is in the placement the address of a
block of the file's image.** -/
theorem text_block {i n : Nat} {lbl : Kraken.Label} (hd : Start.rodata[i]? = some (.label lbl))
    (hn : ((Start.rodata.take i).map minSize).sum + n ≤ (Start.rodata.map minSize).sum) :
    BlockIn f.image (@Kraken.Labels.label! (@Host.exe (Λ.hostOf C)).labels lbl).toBitVec n := by
  letI := Λ.layout C
  obtain ⟨K, hK⟩ := C.parts (p := Λ.pStartRo) (by simp [rest])
  have hi : i < Start.rodata.length := (List.getElem?_eq_some_iff.mp hd).1
  have hm : lbl ∈ Kraken.Program.labels (Start.code ++ Λ.tail) := by
    show lbl ∈ Kraken.Program.labels (chainProg Λ.pStart Λ.rest)
    rw [Chain.labels_eq]
    refine List.mem_flatMap.mpr ⟨Λ.pStartRo, by simp [rest], ?_⟩
    show lbl ∈ Kraken.Program.labels Start.rodata
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hd, rfl⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Kraken.label?_isSome_of_mem hm)
  have hL : Λ.labels.label? lbl = some a := C.sub _ _ ha
  have hat : Λ.labels.label? lbl = some ((Start.code ++ Λ.tail).toExecutable.addrOf (K + i)) :=
    hK.seg.label hK.addr hd
  obtain rfl := Option.some.inj (hL.symm.trans hat)
  have e : @Kraken.Labels.label! (@Host.exe (Λ.hostOf C)).labels lbl =
      (Start.code ++ Λ.tail).toExecutable.addrOf (K + i) := Kraken.Labels.label!_of_label? ha
  rw [e]
  obtain ⟨oi, h1, -⟩ := @walk_take Λ.labels (Λ.startRo.section f) _ _ _ hK.seg.holds i
  have haddr : (Start.code ++ Λ.tail).toExecutable.addrOf (K + i) = (Λ.startRo.section f).at oi :=
    hK.seg.addr hK.addr (Nat.le_of_lt hi) h1
  rw [haddr]
  have hoi : oi = 0 + ((Start.rodata.take i).map minSize).sum :=
    walk_data (L := Λ.labels) (fun d hd => startRo_data d (List.mem_of_mem_take hd)) h1
  have htot : Λ.startRo.filesz = 0 + (Start.rodata.map minSize).sum :=
    walk_data (L := Λ.labels) startRo_data hK.seg.holds
  have ho := Λ.order
  have hmem : Λ.startRo ∈ [Λ.start, Λ.startRo, Λ.text, Λ.textRo] := by simp
  have ea : ((Λ.startRo.section f).at oi).toBitVec.toNat = Λ.startRo.addr + oi :=
    at_toNat (s := Λ.startRo.section f) (by show Λ.startRo.addr + oi < _; omega)
  intro j hj
  rw [BitVec.toNat_add, ea, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  exact Λ.image_of hmem (by omega) (by omega)

/-! ## The image of the checker's text -/

/-- **The image of the checker's text in the placement is a part of the file's image.** -/
theorem imageSet_image {Kc Kr : Nat}
    (hKc : PartAt Λ.labels (Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pText Kc)
    (hKr : PartAt Λ.labels (Start.code ++ Λ.tail) (Λ.layout C).toLayout Λ.pTextRo Kr) {x : Nat}
    (h : @V2.ImageSet (Λ.hostOf C) code ro Kc Kr x) : f.image x := by
  letI := Λ.layout C
  have ho := Λ.order
  rcases h with h | h
  · have hb := imageAt_part (LL := @instLabelsOfHost (Λ.hostOf C)) hKc
      (by show Λ.text.addr + Λ.text.filesz < _; omega) h
    exact Λ.image_of (g := Λ.text) (by simp) hb.1 hb.2
  · have hb := imageAt_part (LL := @instLabelsOfHost (Λ.hostOf C)) hKr
      (by show Λ.textRo.addr + Λ.textRo.filesz < _; omega) h
    exact Λ.image_of (g := Λ.textRo) (by simp) hb.1 hb.2

/-! ## The sets of the statement -/

set_option maxRecDepth 100000 in
/-- **The sets of the statement are related as the proofs of the start code ask**, and the texts that the start
code prints are bytes of the file's image. -/
theorem sets (args : List (List UInt8)) (p0 : Proc) :
    Sets (Λ.hostOf C) f.image (Own p0) (ArgByte args p0) (Readable f args p0) (Writable p0) p0.m.data.dmem where
  ow_wr := fun _ h => Or.inl h
  wr_rd := fun _ h => Or.inl h
  im_rd := fun _ h => Or.inr (Or.inl h)
  ar_rd := fun _ h => Or.inr (Or.inr h)
  fresh := fun x hx => by
    show BitVec.ofNat 64 x.toNat ∉ p0.m.data.dmem
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hx
  doppio := Λ.text_block C (i := 0) rfl (by decide +kernel)
  no_map := Λ.text_block C (i := 9) rfl (by decide +kernel)
  bad_number := Λ.text_block C (i := 68) rfl (by decide +kernel)
  unknown := Λ.text_block C (i := 113) rfl (by decide +kernel)
  no_file := Λ.text_block C (i := 130) rfl (by decide +kernel)
  no_open := Λ.text_block C (i := 144) rfl (by decide +kernel)
  no_read := Λ.text_block C (i := 171) rfl (by decide +kernel)
  too_large := Λ.text_block C (i := 198) rfl (by decide +kernel)
  parse_accept := Λ.text_block C (i := 257) rfl (by decide +kernel)
  no_give_back := Λ.text_block C (i := 313) rfl (by decide +kernel)
  bad_code := Λ.text_block C (i := 348) rfl (by decide +kernel)
  usage := Λ.text_block C (i := 409) rfl (by decide +kernel)
  verdict := Λ.text_block C (i := 445) rfl (by decide +kernel)

end Layer

/-! ## The entry state -/

/-- **At the entry the 8 bytes below the stack pointer may be written, and the command line's bytes are `ArgByte`.** -/
theorem readingA_entry (args : List (List UInt8)) (p0 : Proc) :
    ReadingA (ArgByte args p0) (Writable p0) p0.m.data.dmem args p0.m.data.regs.rsp.toBitVec p0.m.data.dmem where
  slot := blockIn_of_lt (by omega) fun x hx => Or.inr (by
    show (BitVec.ofNat 64 x.toNat - (p0.m.data.regs.rsp.toBitVec - 8#64)).toNat < 8
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hx)
  mono := fun _ h => h
  args :=
    { cells := fun x hx => Or.inl (by
        show (BitVec.ofNat 64 x.toNat - p0.m.data.regs.rsp.toBitVec).toNat < 8 * (args.length + 1)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hx)
      bytes := fun j hj p hpa x hx => Or.inr ⟨j, hj, p, hpa, by
        show (BitVec.ofNat 64 x.toNat - p).toNat ≤ args[j].length
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hx⟩ }

/-! ## The join -/

namespace Layer

variable {f : File} {code ro : Program} (Λ : Layer f code ro)
  (C : Chain Λ.labels f.sections Λ.pStart Λ.rest)
include C

/-- **Every run of the process of the file comes to its exit, every access checked against what the process may
touch**, for any meaning `good` of an ACCEPT. -/
theorem safe_runs {good : ByteArray → Prop} (h64 : System.Platform.numBits = 64)
    (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) {args : List (List UInt8)} {p : Proc}
    (hp : Entry f args p) :
    Eventually (Doppio.stepSafe f args p) (fun q => ∃ status, Doppio.Exits f q status) p := by
  obtain ⟨Kc, hKc⟩ := C.parts (p := Λ.pText) (by simp [rest])
  obtain ⟨Kr, hKr⟩ := C.parts (p := Λ.pTextRo) (by simp [rest])
  have ho := Λ.order
  have hp2 : f.code.Pairwise fun g h => g.addr + g.filesz ≤ h.addr := by
    rw [Λ.code_eq]
    refine List.pairwise_cons.mpr ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hg]
    omega
  have hfit : ∀ g ∈ f.code, g.addr + g.filesz < 2 ^ 64 := by
    rw [Λ.code_eq]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> omega
  have h1 := @start_safe Λ.tail (Λ.layout C) f.image (Own p) (ArgByte args p) (Readable f args p) (Writable p)
    p.m.data.dmem good (Λ.sets C args p) (Λ.osEntries C) code ro Kc Kr hKc.isInfix hKr.isInfix
    (fun x hx => Λ.codeSet_image C hKc hx) (fun x hx => Λ.imageSet_image C hKc hKr hx) h h64
    (sectionHeap (Λ.textRo.section f))
    (by rw [Λ.image_eq C hKr]; exact sectionHeap_holds _ Λ.textRo_fits) p args (Λ.startState C hp)
    (readingA_entry args p)
  have h2 := Placed.processS (W := Λ.layout C) C.placed (Λ.routines C) h1
  refine eventually_of_procStepS hp2 hfit (eventually_trans _ _ _ _ h2 fun q hq => ?_)
  obtain ⟨hex, -, -⟩ := hq
  refine eventually_trans _ _ _ _ (exit_runS (H := Λ.hostOf C) (Λ.routines C) hex) fun q' hq' => .done _ ?_
  exact ⟨_, exits_of_machine hp2 hfit hq'.1⟩

end Layer

/-- **The statement `Safety` of a program file, from its bytes and what the two calls of its checker's text
do**: the file `f` holds the start code and a checker's text (`Layer`), the text is closed and has the two entries, and
its two calls return with every access checked (`Strong.TwoStepG`, at any claim of an ACCEPT). -/
theorem Layer.safety_of {f : File} {code ro : Program} (Λ : Layer f code ro)
    (h64 : System.Platform.numBits = 64) (hC : ClosedText code ro)
    (hparse : V2.PARSE_ENTRY ∈ Kraken.Program.labels code) (hfold : V2.FOLD_ENTRY ∈ Kraken.Program.labels code)
    {good : ByteArray → Prop} (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) : Safety f :=
  fun _ _ hp => Λ.safe_runs (Λ.chain hC hparse hfold) h64 h hp

end Doppio
