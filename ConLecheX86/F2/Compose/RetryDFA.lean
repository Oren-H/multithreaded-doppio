import ConLecheX86.F2.Again.Retry
import ConLecheX86.F2.Again.WalkText
import ConLecheX86.F2.Again.NarrowTiers
import ConLecheX86.F2.Compose.PartsDFA
import ConLecheX86.F2.Compose.TblF2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Again ConLecheX86.F2.Again.Narrow
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose.Supply
open ConLecheX86.F2.Compose.Supply.HclImcMAt
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2 DeclFacts2At)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.TwinApply (LAt)
open ConLecheX86.F2.Compose.B (foldHostOK_of_acc)

namespace ConLecheX86.F2.Compose.TopB

/-- Parts whose stack, arena, layout fact, front and room are the text's read as the text's. -/
theorem reads_of [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {k0 k1 : Nat} {x : CallArgs} {P : ConLecheX86.F2.Compose.C.PartsF2 C R k0 k1}
    (h1 : P.top x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) (h2 : P.B x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (h3 : P.ElOK x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK x)
    (h4 : ConLecheX86.F2.Entries.FrontOutRQ (P.M x).I (P.Q x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) =
      ConLecheX86.F2.Entries.FrontOutRQ (MMi x).I (ConLecheX86.F2.Compose.PinsM.ERec2Q x) x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64))
    (h5 : ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) =
      ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (MMi x).I (ConLecheX86.F2.Compose.PinsM.ERec2 x) x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64))
    (h6 : P.TierIn x = XtM x (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)) : Reads P x := by
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold View ViewAt ConLecheX86.F2.Entries.FrontOutRQ
    unfold ConLecheX86.F2.Entries.FrontOutRQ at h4
    rw [h4, h6, sepExists_sepConj]
  · unfold FoldView StartAt
    rw [h5, h6]; rfl

/-- What a fold asks of its host, with the parts' stack and arena read as the text's. -/
theorem go_of [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {k0 k1 : Nat} {x : CallArgs} {P : ConLecheX86.F2.Compose.C.PartsF2 C R k0 k1}
    (h1 : P.top x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) (h2 : P.B x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (h3 : P.ElOK x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK x)
    (h4 : P.lo x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (hb : ConLecheX86.Prove.F9.ClCheck.BootOK x) (hel : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK x) (hs : SliceOk x.work x.wlen)
    (n1 : StackArea (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64))
    (n2 : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x).toNat + (ConLecheX86.Prove.F9.Decl.room + 80) ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64).toNat)
    (n3 : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x).toNat % 16 = 0) (n4 : WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8)
    (n5 : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length)) (n6 : RdOK (Wof x) 56)
    (n7 : ∀ e : MachineData, e.regs.r14.toBitVec = Wof x → e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → P.ctC.acc (P.ctx x) e) : GoOK P x := by
  refine ⟨hb, h3 ▸ hel, hs, ?_, ?_, ?_, ?_, fun e h14 h15 _ => n7 e h14 (h15.trans h2), n5, n6⟩
  · rw [h1, h4]; exact n1
  · rw [h1, h4]; exact n2
  · rw [h1]; exact n3
  · rw [h1]; exact n4

/-- The tiers' words, access and arena at the supplier's parts, by the host. -/
noncomputable abbrev tiT [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] (b : CallArgs) := armTIAt ConLecheX86.F2.Compose.Supply.S5LawsAt.tiCMAt ConLecheX86.F2.Compose.Supply.S5LawsAt.tiAtF b

set_option maxHeartbeats 1000000 in
/-- **The memory between the two folds, at the supplier's parts.** -/
theorem retry_DFA
    (DF : ∀ [XHost] (a : CallArgs), DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : ∀ [XHost] (a : CallArgs), DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (hEL : ∀ [XHost], ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets)
    (fold : ∀ [XHost] [HostOf C R] (a : CallArgs),
      (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (LAt (fun a => DFA a) a)).Meets 0
        (Kraken.Labels.label! "drv_fold"))
    (F : ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 → FrSideM k0 k1)
    (hfr2 : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1), Hfr2M k0 k1 (F k0 k1 hc hr)) :
    RetryS (fun k0 k1 _ _ _ hc hr =>
      (partsInOfDFA (fun a => DF a) (fun a => DFA a) hEL (fun a => fold a) (F k0 k1 hc hr) (hfr2 k0 k1 hc hr)).parts) := by
  intro X hX k0 k1 hc hr x Rf ra t hT hE hFr ws m0 hargs hacc hM hf hk hm h0
  have hFH := foldHostOK_of_acc hacc
  have hs : SliceOk x.work x.wlen := hargs.1.2.2.2.2.2.2.2.2.1
  have htbl := ConLecheX86.F2.Compose.B.htrd_f2 (X := X) (hH := hX)
  refine retry_of X (fun hc hr => (partsInOfDFA (fun a => DF a) (fun a => DFA a) hEL (fun a => fold a) (F k0 k1 hc hr) (hfr2 k0 k1 hc hr)).parts) hc hr
    (fun s => @reads_of X s k0 k1 x _ rfl rfl rfl rfl rfl rfl) (fun Q hY => @reads_of (X.narrow Q) (sign false) k0 k1 x _ rfl rfl rfl rfl rfl rfl) (fun q h => h.2.2.2) (fun q hq hEQ hI hb hel => ?_) hFH hs hacc.2.2.1 htbl hacc.2.2.2.1 hM hf hk hm h0
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := narrow_facts (X1 := X) hFH hb hel hs htbl hq hI hEQ.2.1 (sign false) (fun b => @ConLecheX86.F2.Compose.PinsM.ERec2 (X.narrow (part x q)) b)
    (@tiT (X.narrow (part x q)) (sign false)) (@ConLecheX86.F2.Compose.Supply.S5LawsAt.roomZAt (X.narrow (part x q))) (@ConLecheX86.F2.Compose.Supply.ArenaAt.armArenaAt (X.narrow (part x q)) (sign false))
    (@arm_top (X.narrow (part x q)) (sign false) x) (@arm_n (X.narrow (part x q)) (sign false) x hel)
  exact @go_of (X.narrow (part x q)) (sign false) k0 k1 x _ rfl rfl rfl rfl hb hel hs n1 n2 n3 n4 n5 n6 n7

end ConLecheX86.F2.Compose.TopB
