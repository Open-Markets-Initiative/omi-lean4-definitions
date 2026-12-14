import Wire

/-!
# Moscow Exchange Order Entry v4.9.5, Exchange messages

Generated from the Fix model, with the proofs its structure calls for: every message decodes back to
what was encoded; MsgType, and each field a message's arms are chosen by, selects the message it names;
BodyLength is written from the body and CheckSum from every byte before it.

Fields are read by tag wherever they stand, as Fix allows, and written in the order the model lists
them. A repeating group keeps its order: its count, then each entry led by its delimiter. A message
carrying a tag its model does not list is not read. Values are kept as their text, byte for byte.

License: MIT No Attribution
-/

namespace Omi.MoexAstsOrderentryFixV495Exchange

/-- No field of this tree is data, so every value ends at the separator -/
def pairing : Pairing := []

structure Header where
  senderCompID : Terminated 1  -- tag 49
  targetCompID : Terminated 1  -- tag 56
  msgSeqNum : Terminated 1  -- tag 34
  possDupFlag : Option (Terminated 1)  -- tag 43
  possResend : Option (Terminated 1)  -- tag 97
  sendingTime : Terminated 1  -- tag 52
  origSendingTime : Option (Terminated 1)  -- tag 122

def Header.parts (record : Header) : List Part :=
  [Part.required [52, 57] record.senderCompID,
   Part.required [53, 54] record.targetCompID,
   Part.required [51, 52] record.msgSeqNum,
   Part.optional [52, 51] record.possDupFlag,
   Part.optional [57, 55] record.possResend,
   Part.required [53, 50] record.sendingTime,
   Part.optional [49, 50, 50] record.origSendingTime]

def Header.tags : List (List (List UInt8)) :=
  [[[52, 57]], [[53, 54]], [[51, 52]], [[52, 51]], [[57, 55]], [[53, 50]], [[49, 50, 50]]]

theorem Header.shape (record : Header) : record.parts.map Part.tags = Header.tags := rfl

def Header.decode (tokens : List Token) : Option Header := do
  let senderCompID ← readRequired [52, 57] tokens
  let targetCompID ← readRequired [53, 54] tokens
  let msgSeqNum ← readRequired [51, 52] tokens
  let possDupFlag ← readOptional [52, 51] tokens
  let possResend ← readOptional [57, 55] tokens
  let sendingTime ← readRequired [53, 50] tokens
  let origSendingTime ← readOptional [49, 50, 50] tokens
  pure { senderCompID, targetCompID, msgSeqNum, possDupFlag, possResend, sendingTime, origSendingTime }

theorem Header.decode_agrees (record : Header) (tokens : List Token)
    (agrees : ∀ tags ∈ Header.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Header.decode tokens = some record := by
  have distinct : Header.tags.flatten.Nodup := by decide +kernel
  have senderCompID := readRequired_part [52, 57] record.senderCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have targetCompID := readRequired_part [53, 54] record.targetCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have msgSeqNum := readRequired_part [51, 52] record.msgSeqNum tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have possDupFlag := readOptional_part [52, 51] record.possDupFlag tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have sendingTime := readRequired_part [53, 50] record.sendingTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have origSendingTime := readOptional_part [49, 50, 50] record.origSendingTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  simp only [Header.decode, senderCompID, targetCompID, msgSeqNum, possDupFlag, possResend, sendingTime, origSendingTime, some_bind] <;> rfl

theorem Header.taken (record : Header) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [52, 57] record.senderCompID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [53, 54] record.targetCompID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [51, 52] record.msgSeqNum (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [52, 51] record.possDupFlag (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [53, 50] record.sendingTime (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [49, 50, 50] record.origSendingTime (by decide) (by decide))
         (paired_none pairing)))))))

structure Logon where
  encryptMethod : Terminated 1  -- tag 98
  heartBtInt : Terminated 1  -- tag 108
  resetSeqNumFlag : Option (Terminated 1)  -- tag 141
  password : Terminated 1  -- tag 554
  newPassword : Option (Terminated 1)  -- tag 925
  sessionStatus : Option (Terminated 1)  -- tag 1409
  cancelOnDisconnect : Option (Terminated 1)  -- tag 6867
  languageID : Option (Terminated 1)  -- tag 6936

def Logon.parts (record : Logon) : List Part :=
  [Part.required [57, 56] record.encryptMethod,
   Part.required [49, 48, 56] record.heartBtInt,
   Part.optional [49, 52, 49] record.resetSeqNumFlag,
   Part.required [53, 53, 52] record.password,
   Part.optional [57, 50, 53] record.newPassword,
   Part.optional [49, 52, 48, 57] record.sessionStatus,
   Part.optional [54, 56, 54, 55] record.cancelOnDisconnect,
   Part.optional [54, 57, 51, 54] record.languageID]

def Logon.tags : List (List (List UInt8)) :=
  [[[57, 56]], [[49, 48, 56]], [[49, 52, 49]], [[53, 53, 52]], [[57, 50, 53]], [[49, 52, 48, 57]], [[54, 56, 54, 55]], [[54, 57, 51, 54]]]

theorem Logon.shape (record : Logon) : record.parts.map Part.tags = Logon.tags := rfl

def Logon.decode (tokens : List Token) : Option Logon := do
  let encryptMethod ← readRequired [57, 56] tokens
  let heartBtInt ← readRequired [49, 48, 56] tokens
  let resetSeqNumFlag ← readOptional [49, 52, 49] tokens
  let password ← readRequired [53, 53, 52] tokens
  let newPassword ← readOptional [57, 50, 53] tokens
  let sessionStatus ← readOptional [49, 52, 48, 57] tokens
  let cancelOnDisconnect ← readOptional [54, 56, 54, 55] tokens
  let languageID ← readOptional [54, 57, 51, 54] tokens
  pure { encryptMethod, heartBtInt, resetSeqNumFlag, password, newPassword, sessionStatus, cancelOnDisconnect, languageID }

theorem Logon.decode_agrees (record : Logon) (tokens : List Token)
    (agrees : ∀ tags ∈ Logon.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Logon.decode tokens = some record := by
  have distinct : Logon.tags.flatten.Nodup := by decide +kernel
  have encryptMethod := readRequired_part [57, 56] record.encryptMethod tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have heartBtInt := readRequired_part [49, 48, 56] record.heartBtInt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have resetSeqNumFlag := readOptional_part [49, 52, 49] record.resetSeqNumFlag tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have password := readRequired_part [53, 53, 52] record.password tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have newPassword := readOptional_part [57, 50, 53] record.newPassword tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have sessionStatus := readOptional_part [49, 52, 48, 57] record.sessionStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have cancelOnDisconnect := readOptional_part [54, 56, 54, 55] record.cancelOnDisconnect tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have languageID := readOptional_part [54, 57, 51, 54] record.languageID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  simp only [Logon.decode, encryptMethod, heartBtInt, resetSeqNumFlag, password, newPassword, sessionStatus, cancelOnDisconnect, languageID, some_bind] <;> rfl

theorem Logon.taken (record : Logon) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [57, 56] record.encryptMethod (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 48, 56] record.heartBtInt (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49, 52, 49] record.resetSeqNumFlag (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 53, 52] record.password (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [57, 50, 53] record.newPassword (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [49, 52, 48, 57] record.sessionStatus (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [54, 56, 54, 55] record.cancelOnDisconnect (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [54, 57, 51, 54] record.languageID (by decide) (by decide))
          (paired_none pairing))))))))

structure Logout where
  text : Option (Terminated 1)  -- tag 58

def Logout.parts (record : Logout) : List Part :=
  [Part.optional [53, 56] record.text]

def Logout.tags : List (List (List UInt8)) :=
  [[[53, 56]]]

theorem Logout.shape (record : Logout) : record.parts.map Part.tags = Logout.tags := rfl

def Logout.decode (tokens : List Token) : Option Logout := do
  let text ← readOptional [53, 56] tokens
  pure { text }

theorem Logout.decode_agrees (record : Logout) (tokens : List Token)
    (agrees : ∀ tags ∈ Logout.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Logout.decode tokens = some record := by
  have distinct : Logout.tags.flatten.Nodup := by decide +kernel
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  simp only [Logout.decode, text, some_bind] <;> rfl

theorem Logout.taken (record : Logout) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
   (paired_none pairing)

structure Heartbeat where
  testReqID : Option (Terminated 1)  -- tag 112

def Heartbeat.parts (record : Heartbeat) : List Part :=
  [Part.optional [49, 49, 50] record.testReqID]

def Heartbeat.tags : List (List (List UInt8)) :=
  [[[49, 49, 50]]]

theorem Heartbeat.shape (record : Heartbeat) : record.parts.map Part.tags = Heartbeat.tags := rfl

def Heartbeat.decode (tokens : List Token) : Option Heartbeat := do
  let testReqID ← readOptional [49, 49, 50] tokens
  pure { testReqID }

theorem Heartbeat.decode_agrees (record : Heartbeat) (tokens : List Token)
    (agrees : ∀ tags ∈ Heartbeat.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Heartbeat.decode tokens = some record := by
  have distinct : Heartbeat.tags.flatten.Nodup := by decide +kernel
  have testReqID := readOptional_part [49, 49, 50] record.testReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  simp only [Heartbeat.decode, testReqID, some_bind] <;> rfl

theorem Heartbeat.taken (record : Heartbeat) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [49, 49, 50] record.testReqID (by decide) (by decide))
   (paired_none pairing)

structure TestRequest where
  testReqID : Terminated 1  -- tag 112

def TestRequest.parts (record : TestRequest) : List Part :=
  [Part.required [49, 49, 50] record.testReqID]

def TestRequest.tags : List (List (List UInt8)) :=
  [[[49, 49, 50]]]

theorem TestRequest.shape (record : TestRequest) : record.parts.map Part.tags = TestRequest.tags := rfl

def TestRequest.decode (tokens : List Token) : Option TestRequest := do
  let testReqID ← readRequired [49, 49, 50] tokens
  pure { testReqID }

theorem TestRequest.decode_agrees (record : TestRequest) (tokens : List Token)
    (agrees : ∀ tags ∈ TestRequest.tags, select tags tokens = select tags (encodeParts record.parts)) :
    TestRequest.decode tokens = some record := by
  have distinct : TestRequest.tags.flatten.Nodup := by decide +kernel
  have testReqID := readRequired_part [49, 49, 50] record.testReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  simp only [TestRequest.decode, testReqID, some_bind] <;> rfl

theorem TestRequest.taken (record : TestRequest) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 49, 50] record.testReqID (by decide) (by decide))
   (paired_none pairing)

structure ResendRequest where
  beginSeqNo : Terminated 1  -- tag 7
  endSeqNo : Terminated 1  -- tag 16

def ResendRequest.parts (record : ResendRequest) : List Part :=
  [Part.required [55] record.beginSeqNo,
   Part.required [49, 54] record.endSeqNo]

def ResendRequest.tags : List (List (List UInt8)) :=
  [[[55]], [[49, 54]]]

theorem ResendRequest.shape (record : ResendRequest) : record.parts.map Part.tags = ResendRequest.tags := rfl

def ResendRequest.decode (tokens : List Token) : Option ResendRequest := do
  let beginSeqNo ← readRequired [55] tokens
  let endSeqNo ← readRequired [49, 54] tokens
  pure { beginSeqNo, endSeqNo }

theorem ResendRequest.decode_agrees (record : ResendRequest) (tokens : List Token)
    (agrees : ∀ tags ∈ ResendRequest.tags, select tags tokens = select tags (encodeParts record.parts)) :
    ResendRequest.decode tokens = some record := by
  have distinct : ResendRequest.tags.flatten.Nodup := by decide +kernel
  have beginSeqNo := readRequired_part [55] record.beginSeqNo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have endSeqNo := readRequired_part [49, 54] record.endSeqNo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [ResendRequest.decode, beginSeqNo, endSeqNo, some_bind] <;> rfl

theorem ResendRequest.taken (record : ResendRequest) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [55] record.beginSeqNo (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 54] record.endSeqNo (by decide) (by decide))
    (paired_none pairing))

structure SequenceReset where
  gapFillFlag : Option (Terminated 1)  -- tag 123
  newSeqNo : Terminated 1  -- tag 36

def SequenceReset.parts (record : SequenceReset) : List Part :=
  [Part.optional [49, 50, 51] record.gapFillFlag,
   Part.required [51, 54] record.newSeqNo]

def SequenceReset.tags : List (List (List UInt8)) :=
  [[[49, 50, 51]], [[51, 54]]]

theorem SequenceReset.shape (record : SequenceReset) : record.parts.map Part.tags = SequenceReset.tags := rfl

def SequenceReset.decode (tokens : List Token) : Option SequenceReset := do
  let gapFillFlag ← readOptional [49, 50, 51] tokens
  let newSeqNo ← readRequired [51, 54] tokens
  pure { gapFillFlag, newSeqNo }

theorem SequenceReset.decode_agrees (record : SequenceReset) (tokens : List Token)
    (agrees : ∀ tags ∈ SequenceReset.tags, select tags tokens = select tags (encodeParts record.parts)) :
    SequenceReset.decode tokens = some record := by
  have distinct : SequenceReset.tags.flatten.Nodup := by decide +kernel
  have gapFillFlag := readOptional_part [49, 50, 51] record.gapFillFlag tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have newSeqNo := readRequired_part [51, 54] record.newSeqNo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [SequenceReset.decode, gapFillFlag, newSeqNo, some_bind] <;> rfl

theorem SequenceReset.taken (record : SequenceReset) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [49, 50, 51] record.gapFillFlag (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [51, 54] record.newSeqNo (by decide) (by decide))
    (paired_none pairing))

structure Reject where
  refSeqNum : Terminated 1  -- tag 45
  refTagID : Option (Terminated 1)  -- tag 371
  refMsgType : Option (Terminated 1)  -- tag 372
  sessionRejectReason : Option (Terminated 1)  -- tag 373
  text : Option (Terminated 1)  -- tag 58

def Reject.parts (record : Reject) : List Part :=
  [Part.required [52, 53] record.refSeqNum,
   Part.optional [51, 55, 49] record.refTagID,
   Part.optional [51, 55, 50] record.refMsgType,
   Part.optional [51, 55, 51] record.sessionRejectReason,
   Part.optional [53, 56] record.text]

def Reject.tags : List (List (List UInt8)) :=
  [[[52, 53]], [[51, 55, 49]], [[51, 55, 50]], [[51, 55, 51]], [[53, 56]]]

theorem Reject.shape (record : Reject) : record.parts.map Part.tags = Reject.tags := rfl

def Reject.decode (tokens : List Token) : Option Reject := do
  let refSeqNum ← readRequired [52, 53] tokens
  let refTagID ← readOptional [51, 55, 49] tokens
  let refMsgType ← readOptional [51, 55, 50] tokens
  let sessionRejectReason ← readOptional [51, 55, 51] tokens
  let text ← readOptional [53, 56] tokens
  pure { refSeqNum, refTagID, refMsgType, sessionRejectReason, text }

theorem Reject.decode_agrees (record : Reject) (tokens : List Token)
    (agrees : ∀ tags ∈ Reject.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Reject.decode tokens = some record := by
  have distinct : Reject.tags.flatten.Nodup := by decide +kernel
  have refSeqNum := readRequired_part [52, 53] record.refSeqNum tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have refTagID := readOptional_part [51, 55, 49] record.refTagID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have refMsgType := readOptional_part [51, 55, 50] record.refMsgType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have sessionRejectReason := readOptional_part [51, 55, 51] record.sessionRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  simp only [Reject.decode, refSeqNum, refTagID, refMsgType, sessionRejectReason, text, some_bind] <;> rfl

theorem Reject.taken (record : Reject) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [52, 53] record.refSeqNum (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [51, 55, 49] record.refTagID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [51, 55, 50] record.refMsgType (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [51, 55, 51] record.sessionRejectReason (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
       (paired_none pairing)))))

structure TradingSessionStatus where
  tradingSessionID : Terminated 1  -- tag 336
  unsolicitedIndicator : Option (Terminated 1)  -- tag 325
  tradSesStatus : Terminated 1  -- tag 340
  text : Option (Terminated 1)  -- tag 58

def TradingSessionStatus.parts (record : TradingSessionStatus) : List Part :=
  [Part.required [51, 51, 54] record.tradingSessionID,
   Part.optional [51, 50, 53] record.unsolicitedIndicator,
   Part.required [51, 52, 48] record.tradSesStatus,
   Part.optional [53, 56] record.text]

def TradingSessionStatus.tags : List (List (List UInt8)) :=
  [[[51, 51, 54]], [[51, 50, 53]], [[51, 52, 48]], [[53, 56]]]

theorem TradingSessionStatus.shape (record : TradingSessionStatus) : record.parts.map Part.tags = TradingSessionStatus.tags := rfl

def TradingSessionStatus.decode (tokens : List Token) : Option TradingSessionStatus := do
  let tradingSessionID ← readRequired [51, 51, 54] tokens
  let unsolicitedIndicator ← readOptional [51, 50, 53] tokens
  let tradSesStatus ← readRequired [51, 52, 48] tokens
  let text ← readOptional [53, 56] tokens
  pure { tradingSessionID, unsolicitedIndicator, tradSesStatus, text }

theorem TradingSessionStatus.decode_agrees (record : TradingSessionStatus) (tokens : List Token)
    (agrees : ∀ tags ∈ TradingSessionStatus.tags, select tags tokens = select tags (encodeParts record.parts)) :
    TradingSessionStatus.decode tokens = some record := by
  have distinct : TradingSessionStatus.tags.flatten.Nodup := by decide +kernel
  have tradingSessionID := readRequired_part [51, 51, 54] record.tradingSessionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have unsolicitedIndicator := readOptional_part [51, 50, 53] record.unsolicitedIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have tradSesStatus := readRequired_part [51, 52, 48] record.tradSesStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  simp only [TradingSessionStatus.decode, tradingSessionID, unsolicitedIndicator, tradSesStatus, text, some_bind] <;> rfl

theorem TradingSessionStatus.taken (record : TradingSessionStatus) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [51, 51, 54] record.tradingSessionID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [51, 50, 53] record.unsolicitedIndicator (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [51, 52, 48] record.tradSesStatus (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
      (paired_none pairing))))

structure NoPartyID where
  partyID : Terminated 1  -- tag 448
  partyIDSource : Option (Terminated 1)  -- tag 447
  partyRole : Option (Terminated 1)  -- tag 452

def NoPartyID.parts (record : NoPartyID) : List Part :=
  [Part.required [52, 52, 56] record.partyID,
   Part.optional [52, 52, 55] record.partyIDSource,
   Part.optional [52, 53, 50] record.partyRole]

def NoPartyID.tags : List (List (List UInt8)) :=
  [[[52, 52, 56]], [[52, 52, 55]], [[52, 53, 50]]]

theorem NoPartyID.shape (record : NoPartyID) : record.parts.map Part.tags = NoPartyID.tags := rfl

def NoPartyID.decode (tokens : List Token) : Option NoPartyID := do
  let partyID ← readRequired [52, 52, 56] tokens
  let partyIDSource ← readOptional [52, 52, 55] tokens
  let partyRole ← readOptional [52, 53, 50] tokens
  pure { partyID, partyIDSource, partyRole }

theorem NoPartyID.decode_agrees (record : NoPartyID) (tokens : List Token)
    (agrees : ∀ tags ∈ NoPartyID.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoPartyID.decode tokens = some record := by
  have distinct : NoPartyID.tags.flatten.Nodup := by decide +kernel
  have partyID := readRequired_part [52, 52, 56] record.partyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have partyIDSource := readOptional_part [52, 52, 55] record.partyIDSource tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have partyRole := readOptional_part [52, 53, 50] record.partyRole tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  simp only [NoPartyID.decode, partyID, partyIDSource, partyRole, some_bind] <;> rfl

theorem NoPartyID.taken (record : NoPartyID) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [52, 52, 56] record.partyID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [52, 52, 55] record.partyIDSource (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [52, 53, 50] record.partyRole (by decide) (by decide))
     (paired_none pairing)))

def NoPartyID.members : List (List UInt8) := NoPartyID.tags.flatten

def NoPartyID.encode (entry : NoPartyID) : List Token := encodeParts entry.parts

theorem NoPartyID.decode_encode (entry : NoPartyID) : NoPartyID.decode entry.encode = some entry :=
  NoPartyID.decode_agrees entry _ (fun _ _ => rfl)

theorem NoPartyID.within (entry : NoPartyID) : ∀ token ∈ entry.encode, token.tag ∈ NoPartyID.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoPartyID.shape] at this

theorem NoPartyID.led (entry : NoPartyID) : Lead [52, 52, 56] entry.encode :=
  lead_parts [52, 52, 56] entry.partyID _ NoPartyID.tags.tail rfl (by decide +kernel)

structure NoMiscFees where
  miscFeeAmt : Terminated 1  -- tag 137
  miscFeeType : Option (Terminated 1)  -- tag 139

def NoMiscFees.parts (record : NoMiscFees) : List Part :=
  [Part.required [49, 51, 55] record.miscFeeAmt,
   Part.optional [49, 51, 57] record.miscFeeType]

def NoMiscFees.tags : List (List (List UInt8)) :=
  [[[49, 51, 55]], [[49, 51, 57]]]

theorem NoMiscFees.shape (record : NoMiscFees) : record.parts.map Part.tags = NoMiscFees.tags := rfl

def NoMiscFees.decode (tokens : List Token) : Option NoMiscFees := do
  let miscFeeAmt ← readRequired [49, 51, 55] tokens
  let miscFeeType ← readOptional [49, 51, 57] tokens
  pure { miscFeeAmt, miscFeeType }

theorem NoMiscFees.decode_agrees (record : NoMiscFees) (tokens : List Token)
    (agrees : ∀ tags ∈ NoMiscFees.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoMiscFees.decode tokens = some record := by
  have distinct : NoMiscFees.tags.flatten.Nodup := by decide +kernel
  have miscFeeAmt := readRequired_part [49, 51, 55] record.miscFeeAmt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have miscFeeType := readOptional_part [49, 51, 57] record.miscFeeType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [NoMiscFees.decode, miscFeeAmt, miscFeeType, some_bind] <;> rfl

theorem NoMiscFees.taken (record : NoMiscFees) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 51, 55] record.miscFeeAmt (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49, 51, 57] record.miscFeeType (by decide) (by decide))
    (paired_none pairing))

def NoMiscFees.members : List (List UInt8) := NoMiscFees.tags.flatten

def NoMiscFees.encode (entry : NoMiscFees) : List Token := encodeParts entry.parts

theorem NoMiscFees.decode_encode (entry : NoMiscFees) : NoMiscFees.decode entry.encode = some entry :=
  NoMiscFees.decode_agrees entry _ (fun _ _ => rfl)

theorem NoMiscFees.within (entry : NoMiscFees) : ∀ token ∈ entry.encode, token.tag ∈ NoMiscFees.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoMiscFees.shape] at this

theorem NoMiscFees.led (entry : NoMiscFees) : Lead [49, 51, 55] entry.encode :=
  lead_parts [49, 51, 55] entry.miscFeeAmt _ NoMiscFees.tags.tail rfl (by decide +kernel)

structure NoTrdRegTimestamps where
  trdRegTimestamp : Terminated 1  -- tag 769
  trdRegTimestampType : Option (Terminated 1)  -- tag 770

def NoTrdRegTimestamps.parts (record : NoTrdRegTimestamps) : List Part :=
  [Part.required [55, 54, 57] record.trdRegTimestamp,
   Part.optional [55, 55, 48] record.trdRegTimestampType]

def NoTrdRegTimestamps.tags : List (List (List UInt8)) :=
  [[[55, 54, 57]], [[55, 55, 48]]]

theorem NoTrdRegTimestamps.shape (record : NoTrdRegTimestamps) : record.parts.map Part.tags = NoTrdRegTimestamps.tags := rfl

def NoTrdRegTimestamps.decode (tokens : List Token) : Option NoTrdRegTimestamps := do
  let trdRegTimestamp ← readRequired [55, 54, 57] tokens
  let trdRegTimestampType ← readOptional [55, 55, 48] tokens
  pure { trdRegTimestamp, trdRegTimestampType }

theorem NoTrdRegTimestamps.decode_agrees (record : NoTrdRegTimestamps) (tokens : List Token)
    (agrees : ∀ tags ∈ NoTrdRegTimestamps.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoTrdRegTimestamps.decode tokens = some record := by
  have distinct : NoTrdRegTimestamps.tags.flatten.Nodup := by decide +kernel
  have trdRegTimestamp := readRequired_part [55, 54, 57] record.trdRegTimestamp tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have trdRegTimestampType := readOptional_part [55, 55, 48] record.trdRegTimestampType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [NoTrdRegTimestamps.decode, trdRegTimestamp, trdRegTimestampType, some_bind] <;> rfl

theorem NoTrdRegTimestamps.taken (record : NoTrdRegTimestamps) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [55, 54, 57] record.trdRegTimestamp (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [55, 55, 48] record.trdRegTimestampType (by decide) (by decide))
    (paired_none pairing))

def NoTrdRegTimestamps.members : List (List UInt8) := NoTrdRegTimestamps.tags.flatten

def NoTrdRegTimestamps.encode (entry : NoTrdRegTimestamps) : List Token := encodeParts entry.parts

theorem NoTrdRegTimestamps.decode_encode (entry : NoTrdRegTimestamps) : NoTrdRegTimestamps.decode entry.encode = some entry :=
  NoTrdRegTimestamps.decode_agrees entry _ (fun _ _ => rfl)

theorem NoTrdRegTimestamps.within (entry : NoTrdRegTimestamps) : ∀ token ∈ entry.encode, token.tag ∈ NoTrdRegTimestamps.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoTrdRegTimestamps.shape] at this

theorem NoTrdRegTimestamps.led (entry : NoTrdRegTimestamps) : Lead [55, 54, 57] entry.encode :=
  lead_parts [55, 54, 57] entry.trdRegTimestamp _ NoTrdRegTimestamps.tags.tail rfl (by decide +kernel)

structure ExecutionReport where
  orderID : Terminated 1  -- tag 37
  secondaryClOrdID : Option (Terminated 1)  -- tag 526
  clOrdID : Terminated 1  -- tag 11
  origClOrdID : Option (Terminated 1)  -- tag 41
  noPartyID : List NoPartyID  -- tag 453
  execID : Terminated 1  -- tag 17
  execType : Terminated 1  -- tag 150
  ordStatus : Terminated 1  -- tag 39
  workingIndicator : Option (Terminated 1)  -- tag 636
  liquidityType : Option (Terminated 1)  -- tag 18182
  ordRejReason : Option (Terminated 1)  -- tag 103
  execRestatementReason : Option (Terminated 1)  -- tag 378
  account : Option (Terminated 1)  -- tag 1
  settlDate : Option (Terminated 1)  -- tag 64
  optionSettlDate : Option (Terminated 1)  -- tag 5020
  optionSettlType : Option (Terminated 1)  -- tag 5459
  symbol : Terminated 1  -- tag 55
  product : Option (Terminated 1)  -- tag 460
  cFICode : Option (Terminated 1)  -- tag 461
  securityType : Option (Terminated 1)  -- tag 167
  side : Option (Terminated 1)  -- tag 54
  orderQty : Option (Terminated 1)  -- tag 38
  cashOrderQty : Option (Terminated 1)  -- tag 152
  ordType : Option (Terminated 1)  -- tag 40
  priceType : Option (Terminated 1)  -- tag 423
  price : Option (Terminated 1)  -- tag 44
  timeInForce : Option (Terminated 1)  -- tag 59
  effectiveTime : Option (Terminated 1)  -- tag 168
  orderCapacity : Option (Terminated 1)  -- tag 528
  orderRestrictions : Option (Terminated 1)  -- tag 529
  lastQty : Option (Terminated 1)  -- tag 32
  lastPx : Option (Terminated 1)  -- tag 31
  tradingSessionID : Terminated 1  -- tag 336
  tradingSessionSubID : Option (Terminated 1)  -- tag 625
  leavesQty : Option (Terminated 1)  -- tag 151
  cumQty : Option (Terminated 1)  -- tag 14
  preMatchedCumQty : Option (Terminated 1)  -- tag 18181
  avgPx : Option (Terminated 1)  -- tag 6
  transactTime : Option (Terminated 1)  -- tag 60
  origTime : Option (Terminated 1)  -- tag 9412
  stipulationValue : Option (Terminated 1)  -- tag 6636
  currencyCode : Option (Terminated 1)  -- tag 6029
  institutionID : Option (Terminated 1)  -- tag 5155
  coverID : Option (Terminated 1)  -- tag 7695
  clientAccID : Option (Terminated 1)  -- tag 7693
  tradeIssueDate : Option (Terminated 1)  -- tag 9173
  origOrderID : Option (Terminated 1)  -- tag 9945
  parentID : Option (Terminated 1)  -- tag 9580
  commission : Option (Terminated 1)  -- tag 12
  commType : Option (Terminated 1)  -- tag 13
  yield : Option (Terminated 1)  -- tag 236
  grossTradeAmt : Option (Terminated 1)  -- tag 381
  accruedInterestAmt : Option (Terminated 1)  -- tag 159
  settlCurrAmt : Option (Terminated 1)  -- tag 119
  text : Option (Terminated 1)  -- tag 58
  noMiscFees : List NoMiscFees  -- tag 136
  noTrdRegTimestamps : List NoTrdRegTimestamps  -- tag 768
  maxPriceLevels : Option (Terminated 1)  -- tag 1090
  mDEntryID : Option (Terminated 1)  -- tag 278
  cxlQty : Option (Terminated 1)  -- tag 84
  lastLiquidityInd : Option (Terminated 1)  -- tag 851
  requestTime : Option (Terminated 1)  -- tag 5979
  ordCancelReason : Option (Terminated 1)  -- tag 9947
  fIFOViolationReason : Option (Terminated 1)  -- tag 5800
  lSecCode : Option (Terminated 1)  -- tag 18180
  tradeThruTime : Option (Terminated 1)  -- tag 5202
  complianceID : Option (Terminated 1)  -- tag 376
  tradeSessionDate : Option (Terminated 1)  -- tag 10529
  orderDate : Option (Terminated 1)  -- tag 18183
  tradeDate : Option (Terminated 1)  -- tag 75

def ExecutionReport.parts (record : ExecutionReport) : List Part :=
  [Part.required [51, 55] record.orderID,
   Part.optional [53, 50, 54] record.secondaryClOrdID,
   Part.required [49, 49] record.clOrdID,
   Part.optional [52, 49] record.origClOrdID,
   Part.group [52, 53, 51] NoPartyID.members NoPartyID.encode NoPartyID.within record.noPartyID,
   Part.required [49, 55] record.execID,
   Part.required [49, 53, 48] record.execType,
   Part.required [51, 57] record.ordStatus,
   Part.optional [54, 51, 54] record.workingIndicator,
   Part.optional [49, 56, 49, 56, 50] record.liquidityType,
   Part.optional [49, 48, 51] record.ordRejReason,
   Part.optional [51, 55, 56] record.execRestatementReason,
   Part.optional [49] record.account,
   Part.optional [54, 52] record.settlDate,
   Part.optional [53, 48, 50, 48] record.optionSettlDate,
   Part.optional [53, 52, 53, 57] record.optionSettlType,
   Part.required [53, 53] record.symbol,
   Part.optional [52, 54, 48] record.product,
   Part.optional [52, 54, 49] record.cFICode,
   Part.optional [49, 54, 55] record.securityType,
   Part.optional [53, 52] record.side,
   Part.optional [51, 56] record.orderQty,
   Part.optional [49, 53, 50] record.cashOrderQty,
   Part.optional [52, 48] record.ordType,
   Part.optional [52, 50, 51] record.priceType,
   Part.optional [52, 52] record.price,
   Part.optional [53, 57] record.timeInForce,
   Part.optional [49, 54, 56] record.effectiveTime,
   Part.optional [53, 50, 56] record.orderCapacity,
   Part.optional [53, 50, 57] record.orderRestrictions,
   Part.optional [51, 50] record.lastQty,
   Part.optional [51, 49] record.lastPx,
   Part.required [51, 51, 54] record.tradingSessionID,
   Part.optional [54, 50, 53] record.tradingSessionSubID,
   Part.optional [49, 53, 49] record.leavesQty,
   Part.optional [49, 52] record.cumQty,
   Part.optional [49, 56, 49, 56, 49] record.preMatchedCumQty,
   Part.optional [54] record.avgPx,
   Part.optional [54, 48] record.transactTime,
   Part.optional [57, 52, 49, 50] record.origTime,
   Part.optional [54, 54, 51, 54] record.stipulationValue,
   Part.optional [54, 48, 50, 57] record.currencyCode,
   Part.optional [53, 49, 53, 53] record.institutionID,
   Part.optional [55, 54, 57, 53] record.coverID,
   Part.optional [55, 54, 57, 51] record.clientAccID,
   Part.optional [57, 49, 55, 51] record.tradeIssueDate,
   Part.optional [57, 57, 52, 53] record.origOrderID,
   Part.optional [57, 53, 56, 48] record.parentID,
   Part.optional [49, 50] record.commission,
   Part.optional [49, 51] record.commType,
   Part.optional [50, 51, 54] record.yield,
   Part.optional [51, 56, 49] record.grossTradeAmt,
   Part.optional [49, 53, 57] record.accruedInterestAmt,
   Part.optional [49, 49, 57] record.settlCurrAmt,
   Part.optional [53, 56] record.text,
   Part.group [49, 51, 54] NoMiscFees.members NoMiscFees.encode NoMiscFees.within record.noMiscFees,
   Part.group [55, 54, 56] NoTrdRegTimestamps.members NoTrdRegTimestamps.encode NoTrdRegTimestamps.within record.noTrdRegTimestamps,
   Part.optional [49, 48, 57, 48] record.maxPriceLevels,
   Part.optional [50, 55, 56] record.mDEntryID,
   Part.optional [56, 52] record.cxlQty,
   Part.optional [56, 53, 49] record.lastLiquidityInd,
   Part.optional [53, 57, 55, 57] record.requestTime,
   Part.optional [57, 57, 52, 55] record.ordCancelReason,
   Part.optional [53, 56, 48, 48] record.fIFOViolationReason,
   Part.optional [49, 56, 49, 56, 48] record.lSecCode,
   Part.optional [53, 50, 48, 50] record.tradeThruTime,
   Part.optional [51, 55, 54] record.complianceID,
   Part.optional [49, 48, 53, 50, 57] record.tradeSessionDate,
   Part.optional [49, 56, 49, 56, 51] record.orderDate,
   Part.optional [55, 53] record.tradeDate]

def ExecutionReport.tags : List (List (List UInt8)) :=
  [[[51, 55]], [[53, 50, 54]], [[49, 49]], [[52, 49]], [52, 53, 51] :: NoPartyID.members, [[49, 55]], [[49, 53, 48]], [[51, 57]], [[54, 51, 54]], [[49, 56, 49, 56, 50]], [[49, 48, 51]], [[51, 55, 56]], [[49]], [[54, 52]], [[53, 48, 50, 48]], [[53, 52, 53, 57]], [[53, 53]], [[52, 54, 48]], [[52, 54, 49]], [[49, 54, 55]], [[53, 52]], [[51, 56]], [[49, 53, 50]], [[52, 48]], [[52, 50, 51]], [[52, 52]], [[53, 57]], [[49, 54, 56]], [[53, 50, 56]], [[53, 50, 57]], [[51, 50]], [[51, 49]], [[51, 51, 54]], [[54, 50, 53]], [[49, 53, 49]], [[49, 52]], [[49, 56, 49, 56, 49]], [[54]], [[54, 48]], [[57, 52, 49, 50]], [[54, 54, 51, 54]], [[54, 48, 50, 57]], [[53, 49, 53, 53]], [[55, 54, 57, 53]], [[55, 54, 57, 51]], [[57, 49, 55, 51]], [[57, 57, 52, 53]], [[57, 53, 56, 48]], [[49, 50]], [[49, 51]], [[50, 51, 54]], [[51, 56, 49]], [[49, 53, 57]], [[49, 49, 57]], [[53, 56]], [49, 51, 54] :: NoMiscFees.members, [55, 54, 56] :: NoTrdRegTimestamps.members, [[49, 48, 57, 48]], [[50, 55, 56]], [[56, 52]], [[56, 53, 49]], [[53, 57, 55, 57]], [[57, 57, 52, 55]], [[53, 56, 48, 48]], [[49, 56, 49, 56, 48]], [[53, 50, 48, 50]], [[51, 55, 54]], [[49, 48, 53, 50, 57]], [[49, 56, 49, 56, 51]], [[55, 53]]]

theorem ExecutionReport.shape (record : ExecutionReport) : record.parts.map Part.tags = ExecutionReport.tags := rfl

def ExecutionReport.decode (tokens : List Token) : Option ExecutionReport := do
  let orderID ← readRequired [51, 55] tokens
  let secondaryClOrdID ← readOptional [53, 50, 54] tokens
  let clOrdID ← readRequired [49, 49] tokens
  let origClOrdID ← readOptional [52, 49] tokens
  let noPartyID ← readGroup [52, 53, 51] [52, 52, 56] NoPartyID.members NoPartyID.decode tokens
  let execID ← readRequired [49, 55] tokens
  let execType ← readRequired [49, 53, 48] tokens
  let ordStatus ← readRequired [51, 57] tokens
  let workingIndicator ← readOptional [54, 51, 54] tokens
  let liquidityType ← readOptional [49, 56, 49, 56, 50] tokens
  let ordRejReason ← readOptional [49, 48, 51] tokens
  let execRestatementReason ← readOptional [51, 55, 56] tokens
  let account ← readOptional [49] tokens
  let settlDate ← readOptional [54, 52] tokens
  let optionSettlDate ← readOptional [53, 48, 50, 48] tokens
  let optionSettlType ← readOptional [53, 52, 53, 57] tokens
  let symbol ← readRequired [53, 53] tokens
  let product ← readOptional [52, 54, 48] tokens
  let cFICode ← readOptional [52, 54, 49] tokens
  let securityType ← readOptional [49, 54, 55] tokens
  let side ← readOptional [53, 52] tokens
  let orderQty ← readOptional [51, 56] tokens
  let cashOrderQty ← readOptional [49, 53, 50] tokens
  let ordType ← readOptional [52, 48] tokens
  let priceType ← readOptional [52, 50, 51] tokens
  let price ← readOptional [52, 52] tokens
  let timeInForce ← readOptional [53, 57] tokens
  let effectiveTime ← readOptional [49, 54, 56] tokens
  let orderCapacity ← readOptional [53, 50, 56] tokens
  let orderRestrictions ← readOptional [53, 50, 57] tokens
  let lastQty ← readOptional [51, 50] tokens
  let lastPx ← readOptional [51, 49] tokens
  let tradingSessionID ← readRequired [51, 51, 54] tokens
  let tradingSessionSubID ← readOptional [54, 50, 53] tokens
  let leavesQty ← readOptional [49, 53, 49] tokens
  let cumQty ← readOptional [49, 52] tokens
  let preMatchedCumQty ← readOptional [49, 56, 49, 56, 49] tokens
  let avgPx ← readOptional [54] tokens
  let transactTime ← readOptional [54, 48] tokens
  let origTime ← readOptional [57, 52, 49, 50] tokens
  let stipulationValue ← readOptional [54, 54, 51, 54] tokens
  let currencyCode ← readOptional [54, 48, 50, 57] tokens
  let institutionID ← readOptional [53, 49, 53, 53] tokens
  let coverID ← readOptional [55, 54, 57, 53] tokens
  let clientAccID ← readOptional [55, 54, 57, 51] tokens
  let tradeIssueDate ← readOptional [57, 49, 55, 51] tokens
  let origOrderID ← readOptional [57, 57, 52, 53] tokens
  let parentID ← readOptional [57, 53, 56, 48] tokens
  let commission ← readOptional [49, 50] tokens
  let commType ← readOptional [49, 51] tokens
  let yield ← readOptional [50, 51, 54] tokens
  let grossTradeAmt ← readOptional [51, 56, 49] tokens
  let accruedInterestAmt ← readOptional [49, 53, 57] tokens
  let settlCurrAmt ← readOptional [49, 49, 57] tokens
  let text ← readOptional [53, 56] tokens
  let noMiscFees ← readGroup [49, 51, 54] [49, 51, 55] NoMiscFees.members NoMiscFees.decode tokens
  let noTrdRegTimestamps ← readGroup [55, 54, 56] [55, 54, 57] NoTrdRegTimestamps.members NoTrdRegTimestamps.decode tokens
  let maxPriceLevels ← readOptional [49, 48, 57, 48] tokens
  let mDEntryID ← readOptional [50, 55, 56] tokens
  let cxlQty ← readOptional [56, 52] tokens
  let lastLiquidityInd ← readOptional [56, 53, 49] tokens
  let requestTime ← readOptional [53, 57, 55, 57] tokens
  let ordCancelReason ← readOptional [57, 57, 52, 55] tokens
  let fIFOViolationReason ← readOptional [53, 56, 48, 48] tokens
  let lSecCode ← readOptional [49, 56, 49, 56, 48] tokens
  let tradeThruTime ← readOptional [53, 50, 48, 50] tokens
  let complianceID ← readOptional [51, 55, 54] tokens
  let tradeSessionDate ← readOptional [49, 48, 53, 50, 57] tokens
  let orderDate ← readOptional [49, 56, 49, 56, 51] tokens
  let tradeDate ← readOptional [55, 53] tokens
  pure { orderID, secondaryClOrdID, clOrdID, origClOrdID, noPartyID, execID, execType, ordStatus, workingIndicator, liquidityType, ordRejReason, execRestatementReason, account, settlDate, optionSettlDate, optionSettlType, symbol, product, cFICode, securityType, side, orderQty, cashOrderQty, ordType, priceType, price, timeInForce, effectiveTime, orderCapacity, orderRestrictions, lastQty, lastPx, tradingSessionID, tradingSessionSubID, leavesQty, cumQty, preMatchedCumQty, avgPx, transactTime, origTime, stipulationValue, currencyCode, institutionID, coverID, clientAccID, tradeIssueDate, origOrderID, parentID, commission, commType, yield, grossTradeAmt, accruedInterestAmt, settlCurrAmt, text, noMiscFees, noTrdRegTimestamps, maxPriceLevels, mDEntryID, cxlQty, lastLiquidityInd, requestTime, ordCancelReason, fIFOViolationReason, lSecCode, tradeThruTime, complianceID, tradeSessionDate, orderDate, tradeDate }

theorem ExecutionReport.decode_agrees (record : ExecutionReport) (tokens : List Token)
    (agrees : ∀ tags ∈ ExecutionReport.tags, select tags tokens = select tags (encodeParts record.parts)) :
    ExecutionReport.decode tokens = some record := by
  have distinct : ExecutionReport.tags.flatten.Nodup := by decide +kernel
  have orderID := readRequired_part [51, 55] record.orderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have secondaryClOrdID := readOptional_part [53, 50, 54] record.secondaryClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have clOrdID := readRequired_part [49, 49] record.clOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have origClOrdID := readOptional_part [52, 49] record.origClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have noPartyID := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyID.members NoPartyID.encode NoPartyID.within NoPartyID.decode NoPartyID.decode_encode NoPartyID.led record.noPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have execID := readRequired_part [49, 55] record.execID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have execType := readRequired_part [49, 53, 48] record.execType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have ordStatus := readRequired_part [51, 57] record.ordStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have workingIndicator := readOptional_part [54, 51, 54] record.workingIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have liquidityType := readOptional_part [49, 56, 49, 56, 50] record.liquidityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have ordRejReason := readOptional_part [49, 48, 51] record.ordRejReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have execRestatementReason := readOptional_part [51, 55, 56] record.execRestatementReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have settlDate := readOptional_part [54, 52] record.settlDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have optionSettlDate := readOptional_part [53, 48, 50, 48] record.optionSettlDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have optionSettlType := readOptional_part [53, 52, 53, 57] record.optionSettlType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have product := readOptional_part [52, 54, 48] record.product tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have cFICode := readOptional_part [52, 54, 49] record.cFICode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have securityType := readOptional_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have side := readOptional_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have orderQty := readOptional_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have cashOrderQty := readOptional_part [49, 53, 50] record.cashOrderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  have ordType := readOptional_part [52, 48] record.ordType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 23 (by decide +kernel)))
  have priceType := readOptional_part [52, 50, 51] record.priceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 24 (by decide +kernel)))
  have price := readOptional_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 25 (by decide +kernel)))
  have timeInForce := readOptional_part [53, 57] record.timeInForce tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 26 (by decide +kernel)))
  have effectiveTime := readOptional_part [49, 54, 56] record.effectiveTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 27 (by decide +kernel)))
  have orderCapacity := readOptional_part [53, 50, 56] record.orderCapacity tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 28 (by decide +kernel)))
  have orderRestrictions := readOptional_part [53, 50, 57] record.orderRestrictions tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 29 (by decide +kernel)))
  have lastQty := readOptional_part [51, 50] record.lastQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 30 (by decide +kernel)))
  have lastPx := readOptional_part [51, 49] record.lastPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 31 (by decide +kernel)))
  have tradingSessionID := readRequired_part [51, 51, 54] record.tradingSessionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 32 (by decide +kernel)))
  have tradingSessionSubID := readOptional_part [54, 50, 53] record.tradingSessionSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 33 (by decide +kernel)))
  have leavesQty := readOptional_part [49, 53, 49] record.leavesQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 34 (by decide +kernel)))
  have cumQty := readOptional_part [49, 52] record.cumQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 35 (by decide +kernel)))
  have preMatchedCumQty := readOptional_part [49, 56, 49, 56, 49] record.preMatchedCumQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 36 (by decide +kernel)))
  have avgPx := readOptional_part [54] record.avgPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 37 (by decide +kernel)))
  have transactTime := readOptional_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 38 (by decide +kernel)))
  have origTime := readOptional_part [57, 52, 49, 50] record.origTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 39 (by decide +kernel)))
  have stipulationValue := readOptional_part [54, 54, 51, 54] record.stipulationValue tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 40 (by decide +kernel)))
  have currencyCode := readOptional_part [54, 48, 50, 57] record.currencyCode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 41 (by decide +kernel)))
  have institutionID := readOptional_part [53, 49, 53, 53] record.institutionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 42 (by decide +kernel)))
  have coverID := readOptional_part [55, 54, 57, 53] record.coverID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 43 (by decide +kernel)))
  have clientAccID := readOptional_part [55, 54, 57, 51] record.clientAccID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 44 (by decide +kernel)))
  have tradeIssueDate := readOptional_part [57, 49, 55, 51] record.tradeIssueDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 45 (by decide +kernel)))
  have origOrderID := readOptional_part [57, 57, 52, 53] record.origOrderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 46 (by decide +kernel)))
  have parentID := readOptional_part [57, 53, 56, 48] record.parentID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 47 (by decide +kernel)))
  have commission := readOptional_part [49, 50] record.commission tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 48 (by decide +kernel)))
  have commType := readOptional_part [49, 51] record.commType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 49 (by decide +kernel)))
  have yield := readOptional_part [50, 51, 54] record.yield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 50 (by decide +kernel)))
  have grossTradeAmt := readOptional_part [51, 56, 49] record.grossTradeAmt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 51 (by decide +kernel)))
  have accruedInterestAmt := readOptional_part [49, 53, 57] record.accruedInterestAmt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 52 (by decide +kernel)))
  have settlCurrAmt := readOptional_part [49, 49, 57] record.settlCurrAmt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 53 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 54 (by decide +kernel)))
  have noMiscFees := readGroup_part [49, 51, 54] [49, 51, 55] NoMiscFees.members NoMiscFees.encode NoMiscFees.within NoMiscFees.decode NoMiscFees.decode_encode NoMiscFees.led record.noMiscFees tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 55 (by decide +kernel)))
  have noTrdRegTimestamps := readGroup_part [55, 54, 56] [55, 54, 57] NoTrdRegTimestamps.members NoTrdRegTimestamps.encode NoTrdRegTimestamps.within NoTrdRegTimestamps.decode NoTrdRegTimestamps.decode_encode NoTrdRegTimestamps.led record.noTrdRegTimestamps tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 56 (by decide +kernel)))
  have maxPriceLevels := readOptional_part [49, 48, 57, 48] record.maxPriceLevels tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 57 (by decide +kernel)))
  have mDEntryID := readOptional_part [50, 55, 56] record.mDEntryID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 58 (by decide +kernel)))
  have cxlQty := readOptional_part [56, 52] record.cxlQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 59 (by decide +kernel)))
  have lastLiquidityInd := readOptional_part [56, 53, 49] record.lastLiquidityInd tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 60 (by decide +kernel)))
  have requestTime := readOptional_part [53, 57, 55, 57] record.requestTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 61 (by decide +kernel)))
  have ordCancelReason := readOptional_part [57, 57, 52, 55] record.ordCancelReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 62 (by decide +kernel)))
  have fIFOViolationReason := readOptional_part [53, 56, 48, 48] record.fIFOViolationReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 63 (by decide +kernel)))
  have lSecCode := readOptional_part [49, 56, 49, 56, 48] record.lSecCode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 64 (by decide +kernel)))
  have tradeThruTime := readOptional_part [53, 50, 48, 50] record.tradeThruTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 65 (by decide +kernel)))
  have complianceID := readOptional_part [51, 55, 54] record.complianceID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 66 (by decide +kernel)))
  have tradeSessionDate := readOptional_part [49, 48, 53, 50, 57] record.tradeSessionDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 67 (by decide +kernel)))
  have orderDate := readOptional_part [49, 56, 49, 56, 51] record.orderDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 68 (by decide +kernel)))
  have tradeDate := readOptional_part [55, 53] record.tradeDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 69 (by decide +kernel)))
  simp only [ExecutionReport.decode, orderID, secondaryClOrdID, clOrdID, origClOrdID, noPartyID, execID, execType, ordStatus, workingIndicator, liquidityType, ordRejReason, execRestatementReason, account, settlDate, optionSettlDate, optionSettlType, symbol, product, cFICode, securityType, side, orderQty, cashOrderQty, ordType, priceType, price, timeInForce, effectiveTime, orderCapacity, orderRestrictions, lastQty, lastPx, tradingSessionID, tradingSessionSubID, leavesQty, cumQty, preMatchedCumQty, avgPx, transactTime, origTime, stipulationValue, currencyCode, institutionID, coverID, clientAccID, tradeIssueDate, origOrderID, parentID, commission, commType, yield, grossTradeAmt, accruedInterestAmt, settlCurrAmt, text, noMiscFees, noTrdRegTimestamps, maxPriceLevels, mDEntryID, cxlQty, lastLiquidityInd, requestTime, ordCancelReason, fIFOViolationReason, lSecCode, tradeThruTime, complianceID, tradeSessionDate, orderDate, tradeDate, some_bind] <;> rfl

theorem ExecutionReport.taken (record : ExecutionReport) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [51, 55] record.orderID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [53, 50, 54] record.secondaryClOrdID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [52, 49] record.origClOrdID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyID.members NoPartyID.encode NoPartyID.within (by decide) (by decide) NoPartyID.taken record.noPartyID)
       (paired_cons pairing _ _ (paired_required pairing [49, 55] record.execID (by decide) (by decide))
        (paired_cons pairing _ _ (paired_required pairing [49, 53, 48] record.execType (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [51, 57] record.ordStatus (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [54, 51, 54] record.workingIndicator (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [49, 56, 49, 56, 50] record.liquidityType (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49, 48, 51] record.ordRejReason (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [51, 55, 56] record.execRestatementReason (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [54, 52] record.settlDate (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [53, 48, 50, 48] record.optionSettlDate (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [53, 52, 53, 57] record.optionSettlType (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [52, 54, 48] record.product (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [52, 54, 49] record.cFICode (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [49, 54, 55] record.securityType (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [53, 52] record.side (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_optional pairing [51, 56] record.orderQty (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_optional pairing [49, 53, 50] record.cashOrderQty (by decide) (by decide))
                         (paired_cons pairing _ _ (paired_optional pairing [52, 48] record.ordType (by decide) (by decide))
                          (paired_cons pairing _ _ (paired_optional pairing [52, 50, 51] record.priceType (by decide) (by decide))
                           (paired_cons pairing _ _ (paired_optional pairing [52, 52] record.price (by decide) (by decide))
                            (paired_cons pairing _ _ (paired_optional pairing [53, 57] record.timeInForce (by decide) (by decide))
                             (paired_cons pairing _ _ (paired_optional pairing [49, 54, 56] record.effectiveTime (by decide) (by decide))
                              (paired_cons pairing _ _ (paired_optional pairing [53, 50, 56] record.orderCapacity (by decide) (by decide))
                               (paired_cons pairing _ _ (paired_optional pairing [53, 50, 57] record.orderRestrictions (by decide) (by decide))
                                (paired_cons pairing _ _ (paired_optional pairing [51, 50] record.lastQty (by decide) (by decide))
                                 (paired_cons pairing _ _ (paired_optional pairing [51, 49] record.lastPx (by decide) (by decide))
                                  (paired_cons pairing _ _ (paired_required pairing [51, 51, 54] record.tradingSessionID (by decide) (by decide))
                                   (paired_cons pairing _ _ (paired_optional pairing [54, 50, 53] record.tradingSessionSubID (by decide) (by decide))
                                    (paired_cons pairing _ _ (paired_optional pairing [49, 53, 49] record.leavesQty (by decide) (by decide))
                                     (paired_cons pairing _ _ (paired_optional pairing [49, 52] record.cumQty (by decide) (by decide))
                                      (paired_cons pairing _ _ (paired_optional pairing [49, 56, 49, 56, 49] record.preMatchedCumQty (by decide) (by decide))
                                       (paired_cons pairing _ _ (paired_optional pairing [54] record.avgPx (by decide) (by decide))
                                        (paired_cons pairing _ _ (paired_optional pairing [54, 48] record.transactTime (by decide) (by decide))
                                         (paired_cons pairing _ _ (paired_optional pairing [57, 52, 49, 50] record.origTime (by decide) (by decide))
                                          (paired_cons pairing _ _ (paired_optional pairing [54, 54, 51, 54] record.stipulationValue (by decide) (by decide))
                                           (paired_cons pairing _ _ (paired_optional pairing [54, 48, 50, 57] record.currencyCode (by decide) (by decide))
                                            (paired_cons pairing _ _ (paired_optional pairing [53, 49, 53, 53] record.institutionID (by decide) (by decide))
                                             (paired_cons pairing _ _ (paired_optional pairing [55, 54, 57, 53] record.coverID (by decide) (by decide))
                                              (paired_cons pairing _ _ (paired_optional pairing [55, 54, 57, 51] record.clientAccID (by decide) (by decide))
                                               (paired_cons pairing _ _ (paired_optional pairing [57, 49, 55, 51] record.tradeIssueDate (by decide) (by decide))
                                                (paired_cons pairing _ _ (paired_optional pairing [57, 57, 52, 53] record.origOrderID (by decide) (by decide))
                                                 (paired_cons pairing _ _ (paired_optional pairing [57, 53, 56, 48] record.parentID (by decide) (by decide))
                                                  (paired_cons pairing _ _ (paired_optional pairing [49, 50] record.commission (by decide) (by decide))
                                                   (paired_cons pairing _ _ (paired_optional pairing [49, 51] record.commType (by decide) (by decide))
                                                    (paired_cons pairing _ _ (paired_optional pairing [50, 51, 54] record.yield (by decide) (by decide))
                                                     (paired_cons pairing _ _ (paired_optional pairing [51, 56, 49] record.grossTradeAmt (by decide) (by decide))
                                                      (paired_cons pairing _ _ (paired_optional pairing [49, 53, 57] record.accruedInterestAmt (by decide) (by decide))
                                                       (paired_cons pairing _ _ (paired_optional pairing [49, 49, 57] record.settlCurrAmt (by decide) (by decide))
                                                        (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
                                                         (paired_cons pairing _ _ (paired_group pairing [49, 51, 54] NoMiscFees.members NoMiscFees.encode NoMiscFees.within (by decide) (by decide) NoMiscFees.taken record.noMiscFees)
                                                          (paired_cons pairing _ _ (paired_group pairing [55, 54, 56] NoTrdRegTimestamps.members NoTrdRegTimestamps.encode NoTrdRegTimestamps.within (by decide) (by decide) NoTrdRegTimestamps.taken record.noTrdRegTimestamps)
                                                           (paired_cons pairing _ _ (paired_optional pairing [49, 48, 57, 48] record.maxPriceLevels (by decide) (by decide))
                                                            (paired_cons pairing _ _ (paired_optional pairing [50, 55, 56] record.mDEntryID (by decide) (by decide))
                                                             (paired_cons pairing _ _ (paired_optional pairing [56, 52] record.cxlQty (by decide) (by decide))
                                                              (paired_cons pairing _ _ (paired_optional pairing [56, 53, 49] record.lastLiquidityInd (by decide) (by decide))
                                                               (paired_cons pairing _ _ (paired_optional pairing [53, 57, 55, 57] record.requestTime (by decide) (by decide))
                                                                (paired_cons pairing _ _ (paired_optional pairing [57, 57, 52, 55] record.ordCancelReason (by decide) (by decide))
                                                                 (paired_cons pairing _ _ (paired_optional pairing [53, 56, 48, 48] record.fIFOViolationReason (by decide) (by decide))
                                                                  (paired_cons pairing _ _ (paired_optional pairing [49, 56, 49, 56, 48] record.lSecCode (by decide) (by decide))
                                                                   (paired_cons pairing _ _ (paired_optional pairing [53, 50, 48, 50] record.tradeThruTime (by decide) (by decide))
                                                                    (paired_cons pairing _ _ (paired_optional pairing [51, 55, 54] record.complianceID (by decide) (by decide))
                                                                     (paired_cons pairing _ _ (paired_optional pairing [49, 48, 53, 50, 57] record.tradeSessionDate (by decide) (by decide))
                                                                      (paired_cons pairing _ _ (paired_optional pairing [49, 56, 49, 56, 51] record.orderDate (by decide) (by decide))
                                                                       (paired_cons pairing _ _ (paired_optional pairing [55, 53] record.tradeDate (by decide) (by decide))
                                                                        (paired_none pairing))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure OrderMassCancelReport where
  clOrdID : Option (Terminated 1)  -- tag 11
  secondaryClOrdID : Option (Terminated 1)  -- tag 526
  orderID : Terminated 1  -- tag 37
  massCancelRequestType : Terminated 1  -- tag 530
  massCancelResponse : Terminated 1  -- tag 531
  massCancelRejectReason : Option (Terminated 1)  -- tag 532
  tradingSessionID : Option (Terminated 1)  -- tag 336
  symbol : Terminated 1  -- tag 55
  product : Option (Terminated 1)  -- tag 460
  cFICode : Option (Terminated 1)  -- tag 461
  securityType : Option (Terminated 1)  -- tag 167
  side : Option (Terminated 1)  -- tag 54
  account : Option (Terminated 1)  -- tag 1
  noPartyID : List NoPartyID  -- tag 453
  text : Option (Terminated 1)  -- tag 58
  transactTime : Option (Terminated 1)  -- tag 60
  origTime : Option (Terminated 1)  -- tag 9412
  requestTime : Option (Terminated 1)  -- tag 5979
  fIFOViolationReason : Option (Terminated 1)  -- tag 5800

def OrderMassCancelReport.parts (record : OrderMassCancelReport) : List Part :=
  [Part.optional [49, 49] record.clOrdID,
   Part.optional [53, 50, 54] record.secondaryClOrdID,
   Part.required [51, 55] record.orderID,
   Part.required [53, 51, 48] record.massCancelRequestType,
   Part.required [53, 51, 49] record.massCancelResponse,
   Part.optional [53, 51, 50] record.massCancelRejectReason,
   Part.optional [51, 51, 54] record.tradingSessionID,
   Part.required [53, 53] record.symbol,
   Part.optional [52, 54, 48] record.product,
   Part.optional [52, 54, 49] record.cFICode,
   Part.optional [49, 54, 55] record.securityType,
   Part.optional [53, 52] record.side,
   Part.optional [49] record.account,
   Part.group [52, 53, 51] NoPartyID.members NoPartyID.encode NoPartyID.within record.noPartyID,
   Part.optional [53, 56] record.text,
   Part.optional [54, 48] record.transactTime,
   Part.optional [57, 52, 49, 50] record.origTime,
   Part.optional [53, 57, 55, 57] record.requestTime,
   Part.optional [53, 56, 48, 48] record.fIFOViolationReason]

def OrderMassCancelReport.tags : List (List (List UInt8)) :=
  [[[49, 49]], [[53, 50, 54]], [[51, 55]], [[53, 51, 48]], [[53, 51, 49]], [[53, 51, 50]], [[51, 51, 54]], [[53, 53]], [[52, 54, 48]], [[52, 54, 49]], [[49, 54, 55]], [[53, 52]], [[49]], [52, 53, 51] :: NoPartyID.members, [[53, 56]], [[54, 48]], [[57, 52, 49, 50]], [[53, 57, 55, 57]], [[53, 56, 48, 48]]]

theorem OrderMassCancelReport.shape (record : OrderMassCancelReport) : record.parts.map Part.tags = OrderMassCancelReport.tags := rfl

def OrderMassCancelReport.decode (tokens : List Token) : Option OrderMassCancelReport := do
  let clOrdID ← readOptional [49, 49] tokens
  let secondaryClOrdID ← readOptional [53, 50, 54] tokens
  let orderID ← readRequired [51, 55] tokens
  let massCancelRequestType ← readRequired [53, 51, 48] tokens
  let massCancelResponse ← readRequired [53, 51, 49] tokens
  let massCancelRejectReason ← readOptional [53, 51, 50] tokens
  let tradingSessionID ← readOptional [51, 51, 54] tokens
  let symbol ← readRequired [53, 53] tokens
  let product ← readOptional [52, 54, 48] tokens
  let cFICode ← readOptional [52, 54, 49] tokens
  let securityType ← readOptional [49, 54, 55] tokens
  let side ← readOptional [53, 52] tokens
  let account ← readOptional [49] tokens
  let noPartyID ← readGroup [52, 53, 51] [52, 52, 56] NoPartyID.members NoPartyID.decode tokens
  let text ← readOptional [53, 56] tokens
  let transactTime ← readOptional [54, 48] tokens
  let origTime ← readOptional [57, 52, 49, 50] tokens
  let requestTime ← readOptional [53, 57, 55, 57] tokens
  let fIFOViolationReason ← readOptional [53, 56, 48, 48] tokens
  pure { clOrdID, secondaryClOrdID, orderID, massCancelRequestType, massCancelResponse, massCancelRejectReason, tradingSessionID, symbol, product, cFICode, securityType, side, account, noPartyID, text, transactTime, origTime, requestTime, fIFOViolationReason }

theorem OrderMassCancelReport.decode_agrees (record : OrderMassCancelReport) (tokens : List Token)
    (agrees : ∀ tags ∈ OrderMassCancelReport.tags, select tags tokens = select tags (encodeParts record.parts)) :
    OrderMassCancelReport.decode tokens = some record := by
  have distinct : OrderMassCancelReport.tags.flatten.Nodup := by decide +kernel
  have clOrdID := readOptional_part [49, 49] record.clOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have secondaryClOrdID := readOptional_part [53, 50, 54] record.secondaryClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have orderID := readRequired_part [51, 55] record.orderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have massCancelRequestType := readRequired_part [53, 51, 48] record.massCancelRequestType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have massCancelResponse := readRequired_part [53, 51, 49] record.massCancelResponse tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have massCancelRejectReason := readOptional_part [53, 51, 50] record.massCancelRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have tradingSessionID := readOptional_part [51, 51, 54] record.tradingSessionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have product := readOptional_part [52, 54, 48] record.product tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have cFICode := readOptional_part [52, 54, 49] record.cFICode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have securityType := readOptional_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have side := readOptional_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have noPartyID := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyID.members NoPartyID.encode NoPartyID.within NoPartyID.decode NoPartyID.decode_encode NoPartyID.led record.noPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have transactTime := readOptional_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have origTime := readOptional_part [57, 52, 49, 50] record.origTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have requestTime := readOptional_part [53, 57, 55, 57] record.requestTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have fIFOViolationReason := readOptional_part [53, 56, 48, 48] record.fIFOViolationReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  simp only [OrderMassCancelReport.decode, clOrdID, secondaryClOrdID, orderID, massCancelRequestType, massCancelResponse, massCancelRejectReason, tradingSessionID, symbol, product, cFICode, securityType, side, account, noPartyID, text, transactTime, origTime, requestTime, fIFOViolationReason, some_bind] <;> rfl

theorem OrderMassCancelReport.taken (record : OrderMassCancelReport) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [49, 49] record.clOrdID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [53, 50, 54] record.secondaryClOrdID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [51, 55] record.orderID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 51, 48] record.massCancelRequestType (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [53, 51, 49] record.massCancelResponse (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [53, 51, 50] record.massCancelRejectReason (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [51, 51, 54] record.tradingSessionID (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [52, 54, 48] record.product (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [52, 54, 49] record.cFICode (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49, 54, 55] record.securityType (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [53, 52] record.side (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
               (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyID.members NoPartyID.encode NoPartyID.within (by decide) (by decide) NoPartyID.taken record.noPartyID)
                (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [54, 48] record.transactTime (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [57, 52, 49, 50] record.origTime (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [53, 57, 55, 57] record.requestTime (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [53, 56, 48, 48] record.fIFOViolationReason (by decide) (by decide))
                     (paired_none pairing)))))))))))))))))))

structure OrderCancelReject where
  orderID : Terminated 1  -- tag 37
  clOrdID : Terminated 1  -- tag 11
  origClOrdID : Option (Terminated 1)  -- tag 41
  ordStatus : Terminated 1  -- tag 39
  cxlRejResponseTo : Terminated 1  -- tag 434
  secondaryClOrdID : Option (Terminated 1)  -- tag 526
  cxlRejReason : Option (Terminated 1)  -- tag 102
  text : Option (Terminated 1)  -- tag 58
  transactTime : Option (Terminated 1)  -- tag 60
  origTime : Option (Terminated 1)  -- tag 9412
  cxlQty : Option (Terminated 1)  -- tag 84
  requestTime : Option (Terminated 1)  -- tag 5979
  ordCancelReason : Option (Terminated 1)  -- tag 9947
  fIFOViolationReason : Option (Terminated 1)  -- tag 5800

def OrderCancelReject.parts (record : OrderCancelReject) : List Part :=
  [Part.required [51, 55] record.orderID,
   Part.required [49, 49] record.clOrdID,
   Part.optional [52, 49] record.origClOrdID,
   Part.required [51, 57] record.ordStatus,
   Part.required [52, 51, 52] record.cxlRejResponseTo,
   Part.optional [53, 50, 54] record.secondaryClOrdID,
   Part.optional [49, 48, 50] record.cxlRejReason,
   Part.optional [53, 56] record.text,
   Part.optional [54, 48] record.transactTime,
   Part.optional [57, 52, 49, 50] record.origTime,
   Part.optional [56, 52] record.cxlQty,
   Part.optional [53, 57, 55, 57] record.requestTime,
   Part.optional [57, 57, 52, 55] record.ordCancelReason,
   Part.optional [53, 56, 48, 48] record.fIFOViolationReason]

def OrderCancelReject.tags : List (List (List UInt8)) :=
  [[[51, 55]], [[49, 49]], [[52, 49]], [[51, 57]], [[52, 51, 52]], [[53, 50, 54]], [[49, 48, 50]], [[53, 56]], [[54, 48]], [[57, 52, 49, 50]], [[56, 52]], [[53, 57, 55, 57]], [[57, 57, 52, 55]], [[53, 56, 48, 48]]]

theorem OrderCancelReject.shape (record : OrderCancelReject) : record.parts.map Part.tags = OrderCancelReject.tags := rfl

def OrderCancelReject.decode (tokens : List Token) : Option OrderCancelReject := do
  let orderID ← readRequired [51, 55] tokens
  let clOrdID ← readRequired [49, 49] tokens
  let origClOrdID ← readOptional [52, 49] tokens
  let ordStatus ← readRequired [51, 57] tokens
  let cxlRejResponseTo ← readRequired [52, 51, 52] tokens
  let secondaryClOrdID ← readOptional [53, 50, 54] tokens
  let cxlRejReason ← readOptional [49, 48, 50] tokens
  let text ← readOptional [53, 56] tokens
  let transactTime ← readOptional [54, 48] tokens
  let origTime ← readOptional [57, 52, 49, 50] tokens
  let cxlQty ← readOptional [56, 52] tokens
  let requestTime ← readOptional [53, 57, 55, 57] tokens
  let ordCancelReason ← readOptional [57, 57, 52, 55] tokens
  let fIFOViolationReason ← readOptional [53, 56, 48, 48] tokens
  pure { orderID, clOrdID, origClOrdID, ordStatus, cxlRejResponseTo, secondaryClOrdID, cxlRejReason, text, transactTime, origTime, cxlQty, requestTime, ordCancelReason, fIFOViolationReason }

theorem OrderCancelReject.decode_agrees (record : OrderCancelReject) (tokens : List Token)
    (agrees : ∀ tags ∈ OrderCancelReject.tags, select tags tokens = select tags (encodeParts record.parts)) :
    OrderCancelReject.decode tokens = some record := by
  have distinct : OrderCancelReject.tags.flatten.Nodup := by decide +kernel
  have orderID := readRequired_part [51, 55] record.orderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have clOrdID := readRequired_part [49, 49] record.clOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have origClOrdID := readOptional_part [52, 49] record.origClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have ordStatus := readRequired_part [51, 57] record.ordStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have cxlRejResponseTo := readRequired_part [52, 51, 52] record.cxlRejResponseTo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have secondaryClOrdID := readOptional_part [53, 50, 54] record.secondaryClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have cxlRejReason := readOptional_part [49, 48, 50] record.cxlRejReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have transactTime := readOptional_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have origTime := readOptional_part [57, 52, 49, 50] record.origTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have cxlQty := readOptional_part [56, 52] record.cxlQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have requestTime := readOptional_part [53, 57, 55, 57] record.requestTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have ordCancelReason := readOptional_part [57, 57, 52, 55] record.ordCancelReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have fIFOViolationReason := readOptional_part [53, 56, 48, 48] record.fIFOViolationReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  simp only [OrderCancelReject.decode, orderID, clOrdID, origClOrdID, ordStatus, cxlRejResponseTo, secondaryClOrdID, cxlRejReason, text, transactTime, origTime, cxlQty, requestTime, ordCancelReason, fIFOViolationReason, some_bind] <;> rfl

theorem OrderCancelReject.taken (record : OrderCancelReject) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [51, 55] record.orderID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [52, 49] record.origClOrdID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [51, 57] record.ordStatus (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [52, 51, 52] record.cxlRejResponseTo (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [53, 50, 54] record.secondaryClOrdID (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [49, 48, 50] record.cxlRejReason (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [54, 48] record.transactTime (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [57, 52, 49, 50] record.origTime (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [56, 52] record.cxlQty (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [53, 57, 55, 57] record.requestTime (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [57, 57, 52, 55] record.ordCancelReason (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [53, 56, 48, 48] record.fIFOViolationReason (by decide) (by decide))
                (paired_none pairing))))))))))))))

structure NoSides where
  side : Terminated 1  -- tag 54
  orderID : Option (Terminated 1)  -- tag 37
  clOrdID : Option (Terminated 1)  -- tag 11
  account : Option (Terminated 1)  -- tag 1
  tradingSessionID : Terminated 1  -- tag 336
  tradingSessionSubID : Option (Terminated 1)  -- tag 625

def NoSides.parts (record : NoSides) : List Part :=
  [Part.required [53, 52] record.side,
   Part.optional [51, 55] record.orderID,
   Part.optional [49, 49] record.clOrdID,
   Part.optional [49] record.account,
   Part.required [51, 51, 54] record.tradingSessionID,
   Part.optional [54, 50, 53] record.tradingSessionSubID]

def NoSides.tags : List (List (List UInt8)) :=
  [[[53, 52]], [[51, 55]], [[49, 49]], [[49]], [[51, 51, 54]], [[54, 50, 53]]]

theorem NoSides.shape (record : NoSides) : record.parts.map Part.tags = NoSides.tags := rfl

def NoSides.decode (tokens : List Token) : Option NoSides := do
  let side ← readRequired [53, 52] tokens
  let orderID ← readOptional [51, 55] tokens
  let clOrdID ← readOptional [49, 49] tokens
  let account ← readOptional [49] tokens
  let tradingSessionID ← readRequired [51, 51, 54] tokens
  let tradingSessionSubID ← readOptional [54, 50, 53] tokens
  pure { side, orderID, clOrdID, account, tradingSessionID, tradingSessionSubID }

theorem NoSides.decode_agrees (record : NoSides) (tokens : List Token)
    (agrees : ∀ tags ∈ NoSides.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoSides.decode tokens = some record := by
  have distinct : NoSides.tags.flatten.Nodup := by decide +kernel
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have orderID := readOptional_part [51, 55] record.orderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have clOrdID := readOptional_part [49, 49] record.clOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have tradingSessionID := readRequired_part [51, 51, 54] record.tradingSessionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have tradingSessionSubID := readOptional_part [54, 50, 53] record.tradingSessionSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  simp only [NoSides.decode, side, orderID, clOrdID, account, tradingSessionID, tradingSessionSubID, some_bind] <;> rfl

theorem NoSides.taken (record : NoSides) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [51, 55] record.orderID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49, 49] record.clOrdID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [51, 51, 54] record.tradingSessionID (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [54, 50, 53] record.tradingSessionSubID (by decide) (by decide))
        (paired_none pairing))))))

def NoSides.members : List (List UInt8) := NoSides.tags.flatten

def NoSides.encode (entry : NoSides) : List Token := encodeParts entry.parts

theorem NoSides.decode_encode (entry : NoSides) : NoSides.decode entry.encode = some entry :=
  NoSides.decode_agrees entry _ (fun _ _ => rfl)

theorem NoSides.within (entry : NoSides) : ∀ token ∈ entry.encode, token.tag ∈ NoSides.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoSides.shape] at this

theorem NoSides.led (entry : NoSides) : Lead [53, 52] entry.encode :=
  lead_parts [53, 52] entry.side _ NoSides.tags.tail rfl (by decide +kernel)

structure TradeCaptureReport where
  tradeReportID : Terminated 1  -- tag 571
  execType : Terminated 1  -- tag 150
  execID : Terminated 1  -- tag 17
  symbol : Terminated 1  -- tag 55
  lastQty : Terminated 1  -- tag 32
  lastPx : Terminated 1  -- tag 31
  transactTime : Terminated 1  -- tag 60
  noSides : List NoSides  -- tag 552

def TradeCaptureReport.parts (record : TradeCaptureReport) : List Part :=
  [Part.required [53, 55, 49] record.tradeReportID,
   Part.required [49, 53, 48] record.execType,
   Part.required [49, 55] record.execID,
   Part.required [53, 53] record.symbol,
   Part.required [51, 50] record.lastQty,
   Part.required [51, 49] record.lastPx,
   Part.required [54, 48] record.transactTime,
   Part.group [53, 53, 50] NoSides.members NoSides.encode NoSides.within record.noSides]

def TradeCaptureReport.tags : List (List (List UInt8)) :=
  [[[53, 55, 49]], [[49, 53, 48]], [[49, 55]], [[53, 53]], [[51, 50]], [[51, 49]], [[54, 48]], [53, 53, 50] :: NoSides.members]

theorem TradeCaptureReport.shape (record : TradeCaptureReport) : record.parts.map Part.tags = TradeCaptureReport.tags := rfl

def TradeCaptureReport.decode (tokens : List Token) : Option TradeCaptureReport := do
  let tradeReportID ← readRequired [53, 55, 49] tokens
  let execType ← readRequired [49, 53, 48] tokens
  let execID ← readRequired [49, 55] tokens
  let symbol ← readRequired [53, 53] tokens
  let lastQty ← readRequired [51, 50] tokens
  let lastPx ← readRequired [51, 49] tokens
  let transactTime ← readRequired [54, 48] tokens
  let noSides ← readGroup [53, 53, 50] [53, 52] NoSides.members NoSides.decode tokens
  pure { tradeReportID, execType, execID, symbol, lastQty, lastPx, transactTime, noSides }

theorem TradeCaptureReport.decode_agrees (record : TradeCaptureReport) (tokens : List Token)
    (agrees : ∀ tags ∈ TradeCaptureReport.tags, select tags tokens = select tags (encodeParts record.parts)) :
    TradeCaptureReport.decode tokens = some record := by
  have distinct : TradeCaptureReport.tags.flatten.Nodup := by decide +kernel
  have tradeReportID := readRequired_part [53, 55, 49] record.tradeReportID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have execType := readRequired_part [49, 53, 48] record.execType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have execID := readRequired_part [49, 55] record.execID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have lastQty := readRequired_part [51, 50] record.lastQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have lastPx := readRequired_part [51, 49] record.lastPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have noSides := readGroup_part [53, 53, 50] [53, 52] NoSides.members NoSides.encode NoSides.within NoSides.decode NoSides.decode_encode NoSides.led record.noSides tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  simp only [TradeCaptureReport.decode, tradeReportID, execType, execID, symbol, lastQty, lastPx, transactTime, noSides, some_bind] <;> rfl

theorem TradeCaptureReport.taken (record : TradeCaptureReport) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 55, 49] record.tradeReportID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 53, 48] record.execType (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [49, 55] record.execID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [51, 50] record.lastQty (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [51, 49] record.lastPx (by decide) (by decide))
        (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
         (paired_cons pairing _ _ (paired_group pairing [53, 53, 50] NoSides.members NoSides.encode NoSides.within (by decide) (by decide) NoSides.taken record.noSides)
          (paired_none pairing))))))))

inductive Message where
  | logon (header : Header) (r0 : Logon)
  | logout (header : Header) (r0 : Logout)
  | heartbeat (header : Header) (r0 : Heartbeat)
  | testRequest (header : Header) (r0 : TestRequest)
  | resendRequest (header : Header) (r0 : ResendRequest)
  | sequenceReset (header : Header) (r0 : SequenceReset)
  | reject (header : Header) (r0 : Reject)
  | tradingSessionStatus (header : Header) (r0 : TradingSessionStatus)
  | executionReport (header : Header) (r0 : ExecutionReport)
  | orderMassCancelReport (header : Header) (r0 : OrderMassCancelReport)
  | orderCancelReject (header : Header) (r0 : OrderCancelReject)
  | tradeCaptureReport (header : Header) (r0 : TradeCaptureReport)

def Message.tokens : Message → List Token
  | .logon header r0 => ⟨[51, 53], [65]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .logout header r0 => ⟨[51, 53], [53]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .heartbeat header r0 => ⟨[51, 53], [48]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .testRequest header r0 => ⟨[51, 53], [49]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .resendRequest header r0 => ⟨[51, 53], [50]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .sequenceReset header r0 => ⟨[51, 53], [52]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .reject header r0 => ⟨[51, 53], [51]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .tradingSessionStatus header r0 => ⟨[51, 53], [104]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .executionReport header r0 => ⟨[51, 53], [56]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .orderMassCancelReport header r0 => ⟨[51, 53], [114]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .orderCancelReject header r0 => ⟨[51, 53], [57]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .tradeCaptureReport header r0 => ⟨[51, 53], [65, 69]⟩ :: encodeParts (header.parts ++ r0.parts)

def Message.decode : List Token → Option Message
  | [] => none
  | token :: rest =>
    if token.tag = [51, 53] then
      if token.value = [65] then
        if known (Header.tags ++ Logon.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Logon.decode rest
          pure (.logon header r0)
        else none
      else if token.value = [53] then
        if known (Header.tags ++ Logout.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Logout.decode rest
          pure (.logout header r0)
        else none
      else if token.value = [48] then
        if known (Header.tags ++ Heartbeat.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Heartbeat.decode rest
          pure (.heartbeat header r0)
        else none
      else if token.value = [49] then
        if known (Header.tags ++ TestRequest.tags) rest then do
          let header ← Header.decode rest
          let r0 ← TestRequest.decode rest
          pure (.testRequest header r0)
        else none
      else if token.value = [50] then
        if known (Header.tags ++ ResendRequest.tags) rest then do
          let header ← Header.decode rest
          let r0 ← ResendRequest.decode rest
          pure (.resendRequest header r0)
        else none
      else if token.value = [52] then
        if known (Header.tags ++ SequenceReset.tags) rest then do
          let header ← Header.decode rest
          let r0 ← SequenceReset.decode rest
          pure (.sequenceReset header r0)
        else none
      else if token.value = [51] then
        if known (Header.tags ++ Reject.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Reject.decode rest
          pure (.reject header r0)
        else none
      else if token.value = [104] then
        if known (Header.tags ++ TradingSessionStatus.tags) rest then do
          let header ← Header.decode rest
          let r0 ← TradingSessionStatus.decode rest
          pure (.tradingSessionStatus header r0)
        else none
      else if token.value = [56] then
        if known (Header.tags ++ ExecutionReport.tags) rest then do
          let header ← Header.decode rest
          let r0 ← ExecutionReport.decode rest
          pure (.executionReport header r0)
        else none
      else if token.value = [114] then
        if known (Header.tags ++ OrderMassCancelReport.tags) rest then do
          let header ← Header.decode rest
          let r0 ← OrderMassCancelReport.decode rest
          pure (.orderMassCancelReport header r0)
        else none
      else if token.value = [57] then
        if known (Header.tags ++ OrderCancelReject.tags) rest then do
          let header ← Header.decode rest
          let r0 ← OrderCancelReject.decode rest
          pure (.orderCancelReject header r0)
        else none
      else if token.value = [65, 69] then
        if known (Header.tags ++ TradeCaptureReport.tags) rest then do
          let header ← Header.decode rest
          let r0 ← TradeCaptureReport.decode rest
          pure (.tradeCaptureReport header r0)
        else none
      else none
    else none

theorem Message.decode_logon (header : Header) (r0 : Logon) :
    Message.decode (Message.tokens (.logon header r0)) = some (.logon header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Logon.tags) rfl rfl (by decide +kernel))
  have c1 := Logon.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Logon.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Logon.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, some_bind] <;> rfl

theorem Message.decode_logout (header : Header) (r0 : Logout) :
    Message.decode (Message.tokens (.logout header r0)) = some (.logout header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Logout.tags) rfl rfl (by decide +kernel))
  have c1 := Logout.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Logout.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Logout.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_heartbeat (header : Header) (r0 : Heartbeat) :
    Message.decode (Message.tokens (.heartbeat header r0)) = some (.heartbeat header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Heartbeat.tags) rfl rfl (by decide +kernel))
  have c1 := Heartbeat.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Heartbeat.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Heartbeat.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_testRequest (header : Header) (r0 : TestRequest) :
    Message.decode (Message.tokens (.testRequest header r0)) = some (.testRequest header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (TestRequest.tags) rfl rfl (by decide +kernel))
  have c1 := TestRequest.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (TestRequest.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ TestRequest.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_resendRequest (header : Header) (r0 : ResendRequest) :
    Message.decode (Message.tokens (.resendRequest header r0)) = some (.resendRequest header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (ResendRequest.tags) rfl rfl (by decide +kernel))
  have c1 := ResendRequest.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (ResendRequest.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ ResendRequest.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_sequenceReset (header : Header) (r0 : SequenceReset) :
    Message.decode (Message.tokens (.sequenceReset header r0)) = some (.sequenceReset header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (SequenceReset.tags) rfl rfl (by decide +kernel))
  have c1 := SequenceReset.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (SequenceReset.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ SequenceReset.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_reject (header : Header) (r0 : Reject) :
    Message.decode (Message.tokens (.reject header r0)) = some (.reject header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Reject.tags) rfl rfl (by decide +kernel))
  have c1 := Reject.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Reject.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Reject.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_tradingSessionStatus (header : Header) (r0 : TradingSessionStatus) :
    Message.decode (Message.tokens (.tradingSessionStatus header r0)) = some (.tradingSessionStatus header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (TradingSessionStatus.tags) rfl rfl (by decide +kernel))
  have c1 := TradingSessionStatus.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (TradingSessionStatus.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ TradingSessionStatus.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_executionReport (header : Header) (r0 : ExecutionReport) :
    Message.decode (Message.tokens (.executionReport header r0)) = some (.executionReport header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (ExecutionReport.tags) rfl rfl (by decide +kernel))
  have c1 := ExecutionReport.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (ExecutionReport.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ ExecutionReport.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_orderMassCancelReport (header : Header) (r0 : OrderMassCancelReport) :
    Message.decode (Message.tokens (.orderMassCancelReport header r0)) = some (.orderMassCancelReport header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (OrderMassCancelReport.tags) rfl rfl (by decide +kernel))
  have c1 := OrderMassCancelReport.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (OrderMassCancelReport.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ OrderMassCancelReport.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_orderCancelReject (header : Header) (r0 : OrderCancelReject) :
    Message.decode (Message.tokens (.orderCancelReject header r0)) = some (.orderCancelReject header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (OrderCancelReject.tags) rfl rfl (by decide +kernel))
  have c1 := OrderCancelReject.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (OrderCancelReject.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ OrderCancelReject.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_tradeCaptureReport (header : Header) (r0 : TradeCaptureReport) :
    Message.decode (Message.tokens (.tradeCaptureReport header r0)) = some (.tradeCaptureReport header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (TradeCaptureReport.tags) rfl rfl (by decide +kernel))
  have c1 := TradeCaptureReport.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (TradeCaptureReport.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ TradeCaptureReport.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_tokens (message : Message) : Message.decode message.tokens = some message := by
  cases message with
  | logon header r0 => exact Message.decode_logon header r0
  | logout header r0 => exact Message.decode_logout header r0
  | heartbeat header r0 => exact Message.decode_heartbeat header r0
  | testRequest header r0 => exact Message.decode_testRequest header r0
  | resendRequest header r0 => exact Message.decode_resendRequest header r0
  | sequenceReset header r0 => exact Message.decode_sequenceReset header r0
  | reject header r0 => exact Message.decode_reject header r0
  | tradingSessionStatus header r0 => exact Message.decode_tradingSessionStatus header r0
  | executionReport header r0 => exact Message.decode_executionReport header r0
  | orderMassCancelReport header r0 => exact Message.decode_orderMassCancelReport header r0
  | orderCancelReject header r0 => exact Message.decode_orderCancelReject header r0
  | tradeCaptureReport header r0 => exact Message.decode_tradeCaptureReport header r0

def Message.encode (message : Message) : List UInt8 := encodeTokens message.tokens

def Message.decodeBytes (bytes : List UInt8) : Option Message := do
  let tokens ← decodeTokens pairing bytes.length bytes
  Message.decode tokens

theorem Message.decodeBytes_logon (header : Header) (r0 : Logon) :
    Message.decodeBytes (Message.encode (.logon header r0)) = some (.logon header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Logon.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_logon header r0

theorem Message.decodeBytes_logout (header : Header) (r0 : Logout) :
    Message.decodeBytes (Message.encode (.logout header r0)) = some (.logout header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [53]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Logout.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_logout header r0

theorem Message.decodeBytes_heartbeat (header : Header) (r0 : Heartbeat) :
    Message.decodeBytes (Message.encode (.heartbeat header r0)) = some (.heartbeat header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [48]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Heartbeat.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_heartbeat header r0

theorem Message.decodeBytes_testRequest (header : Header) (r0 : TestRequest) :
    Message.decodeBytes (Message.encode (.testRequest header r0)) = some (.testRequest header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [49]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (TestRequest.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_testRequest header r0

theorem Message.decodeBytes_resendRequest (header : Header) (r0 : ResendRequest) :
    Message.decodeBytes (Message.encode (.resendRequest header r0)) = some (.resendRequest header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [50]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (ResendRequest.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_resendRequest header r0

theorem Message.decodeBytes_sequenceReset (header : Header) (r0 : SequenceReset) :
    Message.decodeBytes (Message.encode (.sequenceReset header r0)) = some (.sequenceReset header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [52]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (SequenceReset.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_sequenceReset header r0

theorem Message.decodeBytes_reject (header : Header) (r0 : Reject) :
    Message.decodeBytes (Message.encode (.reject header r0)) = some (.reject header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [51]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Reject.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_reject header r0

theorem Message.decodeBytes_tradingSessionStatus (header : Header) (r0 : TradingSessionStatus) :
    Message.decodeBytes (Message.encode (.tradingSessionStatus header r0)) = some (.tradingSessionStatus header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [104]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (TradingSessionStatus.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_tradingSessionStatus header r0

theorem Message.decodeBytes_executionReport (header : Header) (r0 : ExecutionReport) :
    Message.decodeBytes (Message.encode (.executionReport header r0)) = some (.executionReport header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [56]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (ExecutionReport.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_executionReport header r0

theorem Message.decodeBytes_orderMassCancelReport (header : Header) (r0 : OrderMassCancelReport) :
    Message.decodeBytes (Message.encode (.orderMassCancelReport header r0)) = some (.orderMassCancelReport header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [114]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (OrderMassCancelReport.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_orderMassCancelReport header r0

theorem Message.decodeBytes_orderCancelReject (header : Header) (r0 : OrderCancelReject) :
    Message.decodeBytes (Message.encode (.orderCancelReject header r0)) = some (.orderCancelReject header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [57]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (OrderCancelReject.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_orderCancelReject header r0

theorem Message.decodeBytes_tradeCaptureReport (header : Header) (r0 : TradeCaptureReport) :
    Message.decodeBytes (Message.encode (.tradeCaptureReport header r0)) = some (.tradeCaptureReport header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65, 69]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (TradeCaptureReport.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_tradeCaptureReport header r0

theorem Message.decodeBytes_encode (message : Message) : Message.decodeBytes message.encode = some message := by
  cases message with
  | logon header r0 => exact Message.decodeBytes_logon header r0
  | logout header r0 => exact Message.decodeBytes_logout header r0
  | heartbeat header r0 => exact Message.decodeBytes_heartbeat header r0
  | testRequest header r0 => exact Message.decodeBytes_testRequest header r0
  | resendRequest header r0 => exact Message.decodeBytes_resendRequest header r0
  | sequenceReset header r0 => exact Message.decodeBytes_sequenceReset header r0
  | reject header r0 => exact Message.decodeBytes_reject header r0
  | tradingSessionStatus header r0 => exact Message.decodeBytes_tradingSessionStatus header r0
  | executionReport header r0 => exact Message.decodeBytes_executionReport header r0
  | orderMassCancelReport header r0 => exact Message.decodeBytes_orderMassCancelReport header r0
  | orderCancelReject header r0 => exact Message.decodeBytes_orderCancelReject header r0
  | tradeCaptureReport header r0 => exact Message.decodeBytes_tradeCaptureReport header r0

/-- BeginString as the venue fixes it: FIX.4.4 -/
def begin : List UInt8 := [56, 61, 70, 73, 88, 46, 52, 46, 52, 1]

def Packet.encode (message : Message) : List UInt8 := encodeFix begin Message.encode message

def Packet.decode (bytes : List UInt8) : Option (Message × List UInt8) := decodeFix begin Message.decodeBytes bytes

theorem Packet.decode_encode (message : Message) (rest : List UInt8) :
    Packet.decode (Packet.encode message ++ rest) = some (message, rest) :=
  decodeFix_encodeFix begin Message.encode Message.decodeBytes Message.decodeBytes_encode message rest

end Omi.MoexAstsOrderentryFixV495Exchange
