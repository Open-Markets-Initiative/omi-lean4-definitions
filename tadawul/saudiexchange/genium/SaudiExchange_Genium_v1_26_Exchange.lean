import Wire

/-!
# Saudi Exchange  v1.26, Exchange messages

Generated from the Fix model, with the proofs its structure calls for: every message decodes back to
what was encoded; MsgType, and each field a message's arms are chosen by, selects the message it names;
BodyLength is written from the body and CheckSum from every byte before it.

Fields are read by tag wherever they stand, as Fix allows, and written in the order the model lists
them. A repeating group keeps its order: its count, then each entry led by its delimiter. A message
carrying a tag its model does not list is not read. Values are kept as their text, byte for byte.

License: MIT No Attribution
-/

namespace Omi.TadawulSaudiexchangeGeniumFixV126Exchange

/-- Each Length tag counting a data field, and the field it counts -/
def pairing : Pairing :=
  [([51, 53, 52], [51, 53, 53]), ([51, 53, 56], [51, 53, 57])]

structure Header where
  applVerID : Option (Terminated 1)  -- tag 1128
  senderCompID : Terminated 1  -- tag 49
  targetCompID : Terminated 1  -- tag 56
  onBehalfOfCompID : Option (Terminated 1)  -- tag 115
  onBehalfOfSubID : Option (Terminated 1)  -- tag 116
  onBehalfOfLocationID : Option (Terminated 1)  -- tag 144
  deliverToCompID : Option (Terminated 1)  -- tag 128
  msgSeqNum : Terminated 1  -- tag 34
  senderSubID : Option (Terminated 1)  -- tag 50
  senderLocationID : Option (Terminated 1)  -- tag 142
  targetSubID : Option (Terminated 1)  -- tag 57
  targetLocationID : Option (Terminated 1)  -- tag 143
  deliverToSubID : Option (Terminated 1)  -- tag 129
  deliverToLocationID : Option (Terminated 1)  -- tag 145
  possDupFlag : Option (Terminated 1)  -- tag 43
  possResend : Option (Terminated 1)  -- tag 97
  sendingTime : Terminated 1  -- tag 52
  origSendingTime : Option (Terminated 1)  -- tag 122
  messageEncoding : Option (Terminated 1)  -- tag 347
  lastMsgSeqNumProcessed : Option (Terminated 1)  -- tag 369

def Header.parts (record : Header) : List Part :=
  [Part.optional [49, 49, 50, 56] record.applVerID,
   Part.required [52, 57] record.senderCompID,
   Part.required [53, 54] record.targetCompID,
   Part.optional [49, 49, 53] record.onBehalfOfCompID,
   Part.optional [49, 49, 54] record.onBehalfOfSubID,
   Part.optional [49, 52, 52] record.onBehalfOfLocationID,
   Part.optional [49, 50, 56] record.deliverToCompID,
   Part.required [51, 52] record.msgSeqNum,
   Part.optional [53, 48] record.senderSubID,
   Part.optional [49, 52, 50] record.senderLocationID,
   Part.optional [53, 55] record.targetSubID,
   Part.optional [49, 52, 51] record.targetLocationID,
   Part.optional [49, 50, 57] record.deliverToSubID,
   Part.optional [49, 52, 53] record.deliverToLocationID,
   Part.optional [52, 51] record.possDupFlag,
   Part.optional [57, 55] record.possResend,
   Part.required [53, 50] record.sendingTime,
   Part.optional [49, 50, 50] record.origSendingTime,
   Part.optional [51, 52, 55] record.messageEncoding,
   Part.optional [51, 54, 57] record.lastMsgSeqNumProcessed]

def Header.tags : List (List (List UInt8)) :=
  [[[49, 49, 50, 56]], [[52, 57]], [[53, 54]], [[49, 49, 53]], [[49, 49, 54]], [[49, 52, 52]], [[49, 50, 56]], [[51, 52]], [[53, 48]], [[49, 52, 50]], [[53, 55]], [[49, 52, 51]], [[49, 50, 57]], [[49, 52, 53]], [[52, 51]], [[57, 55]], [[53, 50]], [[49, 50, 50]], [[51, 52, 55]], [[51, 54, 57]]]

theorem Header.shape (record : Header) : record.parts.map Part.tags = Header.tags := rfl

def Header.decode (tokens : List Token) : Option Header := do
  let applVerID ← readOptional [49, 49, 50, 56] tokens
  let senderCompID ← readRequired [52, 57] tokens
  let targetCompID ← readRequired [53, 54] tokens
  let onBehalfOfCompID ← readOptional [49, 49, 53] tokens
  let onBehalfOfSubID ← readOptional [49, 49, 54] tokens
  let onBehalfOfLocationID ← readOptional [49, 52, 52] tokens
  let deliverToCompID ← readOptional [49, 50, 56] tokens
  let msgSeqNum ← readRequired [51, 52] tokens
  let senderSubID ← readOptional [53, 48] tokens
  let senderLocationID ← readOptional [49, 52, 50] tokens
  let targetSubID ← readOptional [53, 55] tokens
  let targetLocationID ← readOptional [49, 52, 51] tokens
  let deliverToSubID ← readOptional [49, 50, 57] tokens
  let deliverToLocationID ← readOptional [49, 52, 53] tokens
  let possDupFlag ← readOptional [52, 51] tokens
  let possResend ← readOptional [57, 55] tokens
  let sendingTime ← readRequired [53, 50] tokens
  let origSendingTime ← readOptional [49, 50, 50] tokens
  let messageEncoding ← readOptional [51, 52, 55] tokens
  let lastMsgSeqNumProcessed ← readOptional [51, 54, 57] tokens
  pure { applVerID, senderCompID, targetCompID, onBehalfOfCompID, onBehalfOfSubID, onBehalfOfLocationID, deliverToCompID, msgSeqNum, senderSubID, senderLocationID, targetSubID, targetLocationID, deliverToSubID, deliverToLocationID, possDupFlag, possResend, sendingTime, origSendingTime, messageEncoding, lastMsgSeqNumProcessed }

theorem Header.decode_agrees (record : Header) (tokens : List Token)
    (agrees : ∀ tags ∈ Header.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Header.decode tokens = some record := by
  have distinct : Header.tags.flatten.Nodup := by decide +kernel
  have applVerID := readOptional_part [49, 49, 50, 56] record.applVerID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have senderCompID := readRequired_part [52, 57] record.senderCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have targetCompID := readRequired_part [53, 54] record.targetCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have onBehalfOfCompID := readOptional_part [49, 49, 53] record.onBehalfOfCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have onBehalfOfSubID := readOptional_part [49, 49, 54] record.onBehalfOfSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have onBehalfOfLocationID := readOptional_part [49, 52, 52] record.onBehalfOfLocationID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have deliverToCompID := readOptional_part [49, 50, 56] record.deliverToCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have msgSeqNum := readRequired_part [51, 52] record.msgSeqNum tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have senderSubID := readOptional_part [53, 48] record.senderSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have senderLocationID := readOptional_part [49, 52, 50] record.senderLocationID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have targetSubID := readOptional_part [53, 55] record.targetSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have targetLocationID := readOptional_part [49, 52, 51] record.targetLocationID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have deliverToSubID := readOptional_part [49, 50, 57] record.deliverToSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have deliverToLocationID := readOptional_part [49, 52, 53] record.deliverToLocationID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have possDupFlag := readOptional_part [52, 51] record.possDupFlag tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have sendingTime := readRequired_part [53, 50] record.sendingTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have origSendingTime := readOptional_part [49, 50, 50] record.origSendingTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have messageEncoding := readOptional_part [51, 52, 55] record.messageEncoding tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have lastMsgSeqNumProcessed := readOptional_part [51, 54, 57] record.lastMsgSeqNumProcessed tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  simp only [Header.decode, applVerID, senderCompID, targetCompID, onBehalfOfCompID, onBehalfOfSubID, onBehalfOfLocationID, deliverToCompID, msgSeqNum, senderSubID, senderLocationID, targetSubID, targetLocationID, deliverToSubID, deliverToLocationID, possDupFlag, possResend, sendingTime, origSendingTime, messageEncoding, lastMsgSeqNumProcessed, some_bind] <;> rfl

theorem Header.taken (record : Header) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [49, 49, 50, 56] record.applVerID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [52, 57] record.senderCompID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 54] record.targetCompID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [49, 49, 53] record.onBehalfOfCompID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [49, 49, 54] record.onBehalfOfSubID (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [49, 52, 52] record.onBehalfOfLocationID (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [49, 50, 56] record.deliverToCompID (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [51, 52] record.msgSeqNum (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [53, 48] record.senderSubID (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [49, 52, 50] record.senderLocationID (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [53, 55] record.targetSubID (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [49, 52, 51] record.targetLocationID (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [49, 50, 57] record.deliverToSubID (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [49, 52, 53] record.deliverToLocationID (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [52, 51] record.possDupFlag (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_required pairing [53, 50] record.sendingTime (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [49, 50, 50] record.origSendingTime (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [51, 52, 55] record.messageEncoding (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [51, 54, 57] record.lastMsgSeqNumProcessed (by decide) (by decide))
                      (paired_none pairing))))))))))))))))))))

structure Logon where
  encryptMethod : Terminated 1  -- tag 98
  heartBtInt : Terminated 1  -- tag 108
  resetSeqNumFlag : Option (Terminated 1)  -- tag 141
  defaultApplVerID : Option (Terminated 1)  -- tag 1137
  text : Option (Terminated 1)  -- tag 58

def Logon.parts (record : Logon) : List Part :=
  [Part.required [57, 56] record.encryptMethod,
   Part.required [49, 48, 56] record.heartBtInt,
   Part.optional [49, 52, 49] record.resetSeqNumFlag,
   Part.optional [49, 49, 51, 55] record.defaultApplVerID,
   Part.optional [53, 56] record.text]

def Logon.tags : List (List (List UInt8)) :=
  [[[57, 56]], [[49, 48, 56]], [[49, 52, 49]], [[49, 49, 51, 55]], [[53, 56]]]

theorem Logon.shape (record : Logon) : record.parts.map Part.tags = Logon.tags := rfl

def Logon.decode (tokens : List Token) : Option Logon := do
  let encryptMethod ← readRequired [57, 56] tokens
  let heartBtInt ← readRequired [49, 48, 56] tokens
  let resetSeqNumFlag ← readOptional [49, 52, 49] tokens
  let defaultApplVerID ← readOptional [49, 49, 51, 55] tokens
  let text ← readOptional [53, 56] tokens
  pure { encryptMethod, heartBtInt, resetSeqNumFlag, defaultApplVerID, text }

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
  have defaultApplVerID := readOptional_part [49, 49, 51, 55] record.defaultApplVerID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  simp only [Logon.decode, encryptMethod, heartBtInt, resetSeqNumFlag, defaultApplVerID, text, some_bind] <;> rfl

theorem Logon.taken (record : Logon) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [57, 56] record.encryptMethod (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 48, 56] record.heartBtInt (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49, 52, 49] record.resetSeqNumFlag (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [49, 49, 51, 55] record.defaultApplVerID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
       (paired_none pairing)))))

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

structure BusinessMessageReject where
  refSeqNum : Option (Terminated 1)  -- tag 45
  refMsgType : Terminated 1  -- tag 372
  businessRejectRefID : Option (Terminated 1)  -- tag 379
  businessRejectReason : Terminated 1  -- tag 380
  text : Option (Terminated 1)  -- tag 58

def BusinessMessageReject.parts (record : BusinessMessageReject) : List Part :=
  [Part.optional [52, 53] record.refSeqNum,
   Part.required [51, 55, 50] record.refMsgType,
   Part.optional [51, 55, 57] record.businessRejectRefID,
   Part.required [51, 56, 48] record.businessRejectReason,
   Part.optional [53, 56] record.text]

def BusinessMessageReject.tags : List (List (List UInt8)) :=
  [[[52, 53]], [[51, 55, 50]], [[51, 55, 57]], [[51, 56, 48]], [[53, 56]]]

theorem BusinessMessageReject.shape (record : BusinessMessageReject) : record.parts.map Part.tags = BusinessMessageReject.tags := rfl

def BusinessMessageReject.decode (tokens : List Token) : Option BusinessMessageReject := do
  let refSeqNum ← readOptional [52, 53] tokens
  let refMsgType ← readRequired [51, 55, 50] tokens
  let businessRejectRefID ← readOptional [51, 55, 57] tokens
  let businessRejectReason ← readRequired [51, 56, 48] tokens
  let text ← readOptional [53, 56] tokens
  pure { refSeqNum, refMsgType, businessRejectRefID, businessRejectReason, text }

theorem BusinessMessageReject.decode_agrees (record : BusinessMessageReject) (tokens : List Token)
    (agrees : ∀ tags ∈ BusinessMessageReject.tags, select tags tokens = select tags (encodeParts record.parts)) :
    BusinessMessageReject.decode tokens = some record := by
  have distinct : BusinessMessageReject.tags.flatten.Nodup := by decide +kernel
  have refSeqNum := readOptional_part [52, 53] record.refSeqNum tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have refMsgType := readRequired_part [51, 55, 50] record.refMsgType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have businessRejectRefID := readOptional_part [51, 55, 57] record.businessRejectRefID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have businessRejectReason := readRequired_part [51, 56, 48] record.businessRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  simp only [BusinessMessageReject.decode, refSeqNum, refMsgType, businessRejectRefID, businessRejectReason, text, some_bind] <;> rfl

theorem BusinessMessageReject.taken (record : BusinessMessageReject) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [52, 53] record.refSeqNum (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [51, 55, 50] record.refMsgType (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [51, 55, 57] record.businessRejectRefID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [51, 56, 48] record.businessRejectReason (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
       (paired_none pairing)))))

structure NoPartyIDs where
  partyID : Terminated 1  -- tag 448
  partyIDSource : Option (Terminated 1)  -- tag 447
  partyRole : Option (Terminated 1)  -- tag 452

def NoPartyIDs.parts (record : NoPartyIDs) : List Part :=
  [Part.required [52, 52, 56] record.partyID,
   Part.optional [52, 52, 55] record.partyIDSource,
   Part.optional [52, 53, 50] record.partyRole]

def NoPartyIDs.tags : List (List (List UInt8)) :=
  [[[52, 52, 56]], [[52, 52, 55]], [[52, 53, 50]]]

theorem NoPartyIDs.shape (record : NoPartyIDs) : record.parts.map Part.tags = NoPartyIDs.tags := rfl

def NoPartyIDs.decode (tokens : List Token) : Option NoPartyIDs := do
  let partyID ← readRequired [52, 52, 56] tokens
  let partyIDSource ← readOptional [52, 52, 55] tokens
  let partyRole ← readOptional [52, 53, 50] tokens
  pure { partyID, partyIDSource, partyRole }

theorem NoPartyIDs.decode_agrees (record : NoPartyIDs) (tokens : List Token)
    (agrees : ∀ tags ∈ NoPartyIDs.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoPartyIDs.decode tokens = some record := by
  have distinct : NoPartyIDs.tags.flatten.Nodup := by decide +kernel
  have partyID := readRequired_part [52, 52, 56] record.partyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have partyIDSource := readOptional_part [52, 52, 55] record.partyIDSource tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have partyRole := readOptional_part [52, 53, 50] record.partyRole tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  simp only [NoPartyIDs.decode, partyID, partyIDSource, partyRole, some_bind] <;> rfl

theorem NoPartyIDs.taken (record : NoPartyIDs) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [52, 52, 56] record.partyID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [52, 52, 55] record.partyIDSource (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [52, 53, 50] record.partyRole (by decide) (by decide))
     (paired_none pairing)))

def NoPartyIDs.members : List (List UInt8) := NoPartyIDs.tags.flatten

def NoPartyIDs.encode (entry : NoPartyIDs) : List Token := encodeParts entry.parts

theorem NoPartyIDs.decode_encode (entry : NoPartyIDs) : NoPartyIDs.decode entry.encode = some entry :=
  NoPartyIDs.decode_agrees entry _ (fun _ _ => rfl)

theorem NoPartyIDs.within (entry : NoPartyIDs) : ∀ token ∈ entry.encode, token.tag ∈ NoPartyIDs.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoPartyIDs.shape] at this

theorem NoPartyIDs.led (entry : NoPartyIDs) : Lead [52, 52, 56] entry.encode :=
  lead_parts [52, 52, 56] entry.partyID _ NoPartyIDs.tags.tail rfl (by decide +kernel)

structure ExecutionReport where
  clOrdID : Option (Terminated 1)  -- tag 11
  execID : Terminated 1  -- tag 17
  execInst : Option (Terminated 1)  -- tag 18
  orderID : Terminated 1  -- tag 37
  origClOrdID : Option (Terminated 1)  -- tag 41
  execType : Terminated 1  -- tag 150
  ordStatusReqID : Option (Terminated 1)  -- tag 790
  noPartyIDs : List NoPartyIDs  -- tag 453
  symbol : Terminated 1  -- tag 55
  securitySubType : Option (Terminated 1)  -- tag 762
  account : Option (Terminated 1)  -- tag 1
  avgPx : Option (Terminated 1)  -- tag 6
  cumQty : Terminated 1  -- tag 14
  lastPx : Option (Terminated 1)  -- tag 31
  lastQty : Option (Terminated 1)  -- tag 32
  orderQty : Option (Terminated 1)  -- tag 38
  minQty : Option (Terminated 1)  -- tag 110
  ordStatus : Terminated 1  -- tag 39
  ordType : Option (Terminated 1)  -- tag 40
  price : Option (Terminated 1)  -- tag 44
  triggerType : Option (Terminated 1)  -- tag 1100
  triggerAction : Option (Terminated 1)  -- tag 1101
  triggerPrice : Option (Terminated 1)  -- tag 1102
  triggerPriceType : Option (Terminated 1)  -- tag 1107
  triggerPriceDirection : Option (Terminated 1)  -- tag 1109
  side : Terminated 1  -- tag 54
  timeInForce : Option (Terminated 1)  -- tag 59
  transactTime : Terminated 1  -- tag 60
  tradeDate : Option (Terminated 1)  -- tag 75
  expireDate : Option (Terminated 1)  -- tag 432
  expireTime : Option (Terminated 1)  -- tag 126
  settlDate : Option (Terminated 1)  -- tag 64
  ordRejReason : Option (Terminated 1)  -- tag 103
  leavesQty : Terminated 1  -- tag 151
  yield : Option (Terminated 1)  -- tag 236
  grossTradeAmt : Option (Terminated 1)  -- tag 381
  trdMatchID : Option (Terminated 1)  -- tag 880
  aggressorIndicator : Option (Terminated 1)  -- tag 1057
  displayQty : Option (Terminated 1)  -- tag 1138
  orderCapacity : Option (Terminated 1)  -- tag 528
  text : Option (Terminated 1)  -- tag 58
  positionEffect : Option (Terminated 1)  -- tag 77
  copyMsgIndicator : Option (Terminated 1)  -- tag 797
  securityIDSource : Option (Terminated 1)  -- tag 22
  securityType : Option (Terminated 1)  -- tag 167
  cFICode : Option (Terminated 1)  -- tag 461
  handlInst : Option (Terminated 1)  -- tag 21
  lastMkt : Option (Terminated 1)  -- tag 30
  lastLiquidityInd : Option (Terminated 1)  -- tag 851
  currency : Option (Terminated 1)  -- tag 15

def ExecutionReport.parts (record : ExecutionReport) : List Part :=
  [Part.optional [49, 49] record.clOrdID,
   Part.required [49, 55] record.execID,
   Part.optional [49, 56] record.execInst,
   Part.required [51, 55] record.orderID,
   Part.optional [52, 49] record.origClOrdID,
   Part.required [49, 53, 48] record.execType,
   Part.optional [55, 57, 48] record.ordStatusReqID,
   Part.group [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within record.noPartyIDs,
   Part.required [53, 53] record.symbol,
   Part.optional [55, 54, 50] record.securitySubType,
   Part.optional [49] record.account,
   Part.optional [54] record.avgPx,
   Part.required [49, 52] record.cumQty,
   Part.optional [51, 49] record.lastPx,
   Part.optional [51, 50] record.lastQty,
   Part.optional [51, 56] record.orderQty,
   Part.optional [49, 49, 48] record.minQty,
   Part.required [51, 57] record.ordStatus,
   Part.optional [52, 48] record.ordType,
   Part.optional [52, 52] record.price,
   Part.optional [49, 49, 48, 48] record.triggerType,
   Part.optional [49, 49, 48, 49] record.triggerAction,
   Part.optional [49, 49, 48, 50] record.triggerPrice,
   Part.optional [49, 49, 48, 55] record.triggerPriceType,
   Part.optional [49, 49, 48, 57] record.triggerPriceDirection,
   Part.required [53, 52] record.side,
   Part.optional [53, 57] record.timeInForce,
   Part.required [54, 48] record.transactTime,
   Part.optional [55, 53] record.tradeDate,
   Part.optional [52, 51, 50] record.expireDate,
   Part.optional [49, 50, 54] record.expireTime,
   Part.optional [54, 52] record.settlDate,
   Part.optional [49, 48, 51] record.ordRejReason,
   Part.required [49, 53, 49] record.leavesQty,
   Part.optional [50, 51, 54] record.yield,
   Part.optional [51, 56, 49] record.grossTradeAmt,
   Part.optional [56, 56, 48] record.trdMatchID,
   Part.optional [49, 48, 53, 55] record.aggressorIndicator,
   Part.optional [49, 49, 51, 56] record.displayQty,
   Part.optional [53, 50, 56] record.orderCapacity,
   Part.optional [53, 56] record.text,
   Part.optional [55, 55] record.positionEffect,
   Part.optional [55, 57, 55] record.copyMsgIndicator,
   Part.optional [50, 50] record.securityIDSource,
   Part.optional [49, 54, 55] record.securityType,
   Part.optional [52, 54, 49] record.cFICode,
   Part.optional [50, 49] record.handlInst,
   Part.optional [51, 48] record.lastMkt,
   Part.optional [56, 53, 49] record.lastLiquidityInd,
   Part.optional [49, 53] record.currency]

def ExecutionReport.tags : List (List (List UInt8)) :=
  [[[49, 49]], [[49, 55]], [[49, 56]], [[51, 55]], [[52, 49]], [[49, 53, 48]], [[55, 57, 48]], [52, 53, 51] :: NoPartyIDs.members, [[53, 53]], [[55, 54, 50]], [[49]], [[54]], [[49, 52]], [[51, 49]], [[51, 50]], [[51, 56]], [[49, 49, 48]], [[51, 57]], [[52, 48]], [[52, 52]], [[49, 49, 48, 48]], [[49, 49, 48, 49]], [[49, 49, 48, 50]], [[49, 49, 48, 55]], [[49, 49, 48, 57]], [[53, 52]], [[53, 57]], [[54, 48]], [[55, 53]], [[52, 51, 50]], [[49, 50, 54]], [[54, 52]], [[49, 48, 51]], [[49, 53, 49]], [[50, 51, 54]], [[51, 56, 49]], [[56, 56, 48]], [[49, 48, 53, 55]], [[49, 49, 51, 56]], [[53, 50, 56]], [[53, 56]], [[55, 55]], [[55, 57, 55]], [[50, 50]], [[49, 54, 55]], [[52, 54, 49]], [[50, 49]], [[51, 48]], [[56, 53, 49]], [[49, 53]]]

theorem ExecutionReport.shape (record : ExecutionReport) : record.parts.map Part.tags = ExecutionReport.tags := rfl

def ExecutionReport.decode (tokens : List Token) : Option ExecutionReport := do
  let clOrdID ← readOptional [49, 49] tokens
  let execID ← readRequired [49, 55] tokens
  let execInst ← readOptional [49, 56] tokens
  let orderID ← readRequired [51, 55] tokens
  let origClOrdID ← readOptional [52, 49] tokens
  let execType ← readRequired [49, 53, 48] tokens
  let ordStatusReqID ← readOptional [55, 57, 48] tokens
  let noPartyIDs ← readGroup [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.decode tokens
  let symbol ← readRequired [53, 53] tokens
  let securitySubType ← readOptional [55, 54, 50] tokens
  let account ← readOptional [49] tokens
  let avgPx ← readOptional [54] tokens
  let cumQty ← readRequired [49, 52] tokens
  let lastPx ← readOptional [51, 49] tokens
  let lastQty ← readOptional [51, 50] tokens
  let orderQty ← readOptional [51, 56] tokens
  let minQty ← readOptional [49, 49, 48] tokens
  let ordStatus ← readRequired [51, 57] tokens
  let ordType ← readOptional [52, 48] tokens
  let price ← readOptional [52, 52] tokens
  let triggerType ← readOptional [49, 49, 48, 48] tokens
  let triggerAction ← readOptional [49, 49, 48, 49] tokens
  let triggerPrice ← readOptional [49, 49, 48, 50] tokens
  let triggerPriceType ← readOptional [49, 49, 48, 55] tokens
  let triggerPriceDirection ← readOptional [49, 49, 48, 57] tokens
  let side ← readRequired [53, 52] tokens
  let timeInForce ← readOptional [53, 57] tokens
  let transactTime ← readRequired [54, 48] tokens
  let tradeDate ← readOptional [55, 53] tokens
  let expireDate ← readOptional [52, 51, 50] tokens
  let expireTime ← readOptional [49, 50, 54] tokens
  let settlDate ← readOptional [54, 52] tokens
  let ordRejReason ← readOptional [49, 48, 51] tokens
  let leavesQty ← readRequired [49, 53, 49] tokens
  let yield ← readOptional [50, 51, 54] tokens
  let grossTradeAmt ← readOptional [51, 56, 49] tokens
  let trdMatchID ← readOptional [56, 56, 48] tokens
  let aggressorIndicator ← readOptional [49, 48, 53, 55] tokens
  let displayQty ← readOptional [49, 49, 51, 56] tokens
  let orderCapacity ← readOptional [53, 50, 56] tokens
  let text ← readOptional [53, 56] tokens
  let positionEffect ← readOptional [55, 55] tokens
  let copyMsgIndicator ← readOptional [55, 57, 55] tokens
  let securityIDSource ← readOptional [50, 50] tokens
  let securityType ← readOptional [49, 54, 55] tokens
  let cFICode ← readOptional [52, 54, 49] tokens
  let handlInst ← readOptional [50, 49] tokens
  let lastMkt ← readOptional [51, 48] tokens
  let lastLiquidityInd ← readOptional [56, 53, 49] tokens
  let currency ← readOptional [49, 53] tokens
  pure { clOrdID, execID, execInst, orderID, origClOrdID, execType, ordStatusReqID, noPartyIDs, symbol, securitySubType, account, avgPx, cumQty, lastPx, lastQty, orderQty, minQty, ordStatus, ordType, price, triggerType, triggerAction, triggerPrice, triggerPriceType, triggerPriceDirection, side, timeInForce, transactTime, tradeDate, expireDate, expireTime, settlDate, ordRejReason, leavesQty, yield, grossTradeAmt, trdMatchID, aggressorIndicator, displayQty, orderCapacity, text, positionEffect, copyMsgIndicator, securityIDSource, securityType, cFICode, handlInst, lastMkt, lastLiquidityInd, currency }

theorem ExecutionReport.decode_agrees (record : ExecutionReport) (tokens : List Token)
    (agrees : ∀ tags ∈ ExecutionReport.tags, select tags tokens = select tags (encodeParts record.parts)) :
    ExecutionReport.decode tokens = some record := by
  have distinct : ExecutionReport.tags.flatten.Nodup := by decide +kernel
  have clOrdID := readOptional_part [49, 49] record.clOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have execID := readRequired_part [49, 55] record.execID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have execInst := readOptional_part [49, 56] record.execInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have orderID := readRequired_part [51, 55] record.orderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have origClOrdID := readOptional_part [52, 49] record.origClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have execType := readRequired_part [49, 53, 48] record.execType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have ordStatusReqID := readOptional_part [55, 57, 48] record.ordStatusReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have noPartyIDs := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within NoPartyIDs.decode NoPartyIDs.decode_encode NoPartyIDs.led record.noPartyIDs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have securitySubType := readOptional_part [55, 54, 50] record.securitySubType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have avgPx := readOptional_part [54] record.avgPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have cumQty := readRequired_part [49, 52] record.cumQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have lastPx := readOptional_part [51, 49] record.lastPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have lastQty := readOptional_part [51, 50] record.lastQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have orderQty := readOptional_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have minQty := readOptional_part [49, 49, 48] record.minQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have ordStatus := readRequired_part [51, 57] record.ordStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have ordType := readOptional_part [52, 48] record.ordType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have price := readOptional_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have triggerType := readOptional_part [49, 49, 48, 48] record.triggerType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have triggerAction := readOptional_part [49, 49, 48, 49] record.triggerAction tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have triggerPrice := readOptional_part [49, 49, 48, 50] record.triggerPrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  have triggerPriceType := readOptional_part [49, 49, 48, 55] record.triggerPriceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 23 (by decide +kernel)))
  have triggerPriceDirection := readOptional_part [49, 49, 48, 57] record.triggerPriceDirection tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 24 (by decide +kernel)))
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 25 (by decide +kernel)))
  have timeInForce := readOptional_part [53, 57] record.timeInForce tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 26 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 27 (by decide +kernel)))
  have tradeDate := readOptional_part [55, 53] record.tradeDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 28 (by decide +kernel)))
  have expireDate := readOptional_part [52, 51, 50] record.expireDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 29 (by decide +kernel)))
  have expireTime := readOptional_part [49, 50, 54] record.expireTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 30 (by decide +kernel)))
  have settlDate := readOptional_part [54, 52] record.settlDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 31 (by decide +kernel)))
  have ordRejReason := readOptional_part [49, 48, 51] record.ordRejReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 32 (by decide +kernel)))
  have leavesQty := readRequired_part [49, 53, 49] record.leavesQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 33 (by decide +kernel)))
  have yield := readOptional_part [50, 51, 54] record.yield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 34 (by decide +kernel)))
  have grossTradeAmt := readOptional_part [51, 56, 49] record.grossTradeAmt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 35 (by decide +kernel)))
  have trdMatchID := readOptional_part [56, 56, 48] record.trdMatchID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 36 (by decide +kernel)))
  have aggressorIndicator := readOptional_part [49, 48, 53, 55] record.aggressorIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 37 (by decide +kernel)))
  have displayQty := readOptional_part [49, 49, 51, 56] record.displayQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 38 (by decide +kernel)))
  have orderCapacity := readOptional_part [53, 50, 56] record.orderCapacity tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 39 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 40 (by decide +kernel)))
  have positionEffect := readOptional_part [55, 55] record.positionEffect tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 41 (by decide +kernel)))
  have copyMsgIndicator := readOptional_part [55, 57, 55] record.copyMsgIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 42 (by decide +kernel)))
  have securityIDSource := readOptional_part [50, 50] record.securityIDSource tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 43 (by decide +kernel)))
  have securityType := readOptional_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 44 (by decide +kernel)))
  have cFICode := readOptional_part [52, 54, 49] record.cFICode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 45 (by decide +kernel)))
  have handlInst := readOptional_part [50, 49] record.handlInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 46 (by decide +kernel)))
  have lastMkt := readOptional_part [51, 48] record.lastMkt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 47 (by decide +kernel)))
  have lastLiquidityInd := readOptional_part [56, 53, 49] record.lastLiquidityInd tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 48 (by decide +kernel)))
  have currency := readOptional_part [49, 53] record.currency tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 49 (by decide +kernel)))
  simp only [ExecutionReport.decode, clOrdID, execID, execInst, orderID, origClOrdID, execType, ordStatusReqID, noPartyIDs, symbol, securitySubType, account, avgPx, cumQty, lastPx, lastQty, orderQty, minQty, ordStatus, ordType, price, triggerType, triggerAction, triggerPrice, triggerPriceType, triggerPriceDirection, side, timeInForce, transactTime, tradeDate, expireDate, expireTime, settlDate, ordRejReason, leavesQty, yield, grossTradeAmt, trdMatchID, aggressorIndicator, displayQty, orderCapacity, text, positionEffect, copyMsgIndicator, securityIDSource, securityType, cFICode, handlInst, lastMkt, lastLiquidityInd, currency, some_bind] <;> rfl

theorem ExecutionReport.taken (record : ExecutionReport) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [49, 49] record.clOrdID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 55] record.execID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49, 56] record.execInst (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [51, 55] record.orderID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [52, 49] record.origClOrdID (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [49, 53, 48] record.execType (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [55, 57, 48] record.ordStatusReqID (by decide) (by decide))
         (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within (by decide) (by decide) NoPartyIDs.taken record.noPartyIDs)
          (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [55, 54, 50] record.securitySubType (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [54] record.avgPx (by decide) (by decide))
              (paired_cons pairing _ _ (paired_required pairing [49, 52] record.cumQty (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [51, 49] record.lastPx (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [51, 50] record.lastQty (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [51, 56] record.orderQty (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [49, 49, 48] record.minQty (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_required pairing [51, 57] record.ordStatus (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [52, 48] record.ordType (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [52, 52] record.price (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [49, 49, 48, 48] record.triggerType (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_optional pairing [49, 49, 48, 49] record.triggerAction (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_optional pairing [49, 49, 48, 50] record.triggerPrice (by decide) (by decide))
                         (paired_cons pairing _ _ (paired_optional pairing [49, 49, 48, 55] record.triggerPriceType (by decide) (by decide))
                          (paired_cons pairing _ _ (paired_optional pairing [49, 49, 48, 57] record.triggerPriceDirection (by decide) (by decide))
                           (paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
                            (paired_cons pairing _ _ (paired_optional pairing [53, 57] record.timeInForce (by decide) (by decide))
                             (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
                              (paired_cons pairing _ _ (paired_optional pairing [55, 53] record.tradeDate (by decide) (by decide))
                               (paired_cons pairing _ _ (paired_optional pairing [52, 51, 50] record.expireDate (by decide) (by decide))
                                (paired_cons pairing _ _ (paired_optional pairing [49, 50, 54] record.expireTime (by decide) (by decide))
                                 (paired_cons pairing _ _ (paired_optional pairing [54, 52] record.settlDate (by decide) (by decide))
                                  (paired_cons pairing _ _ (paired_optional pairing [49, 48, 51] record.ordRejReason (by decide) (by decide))
                                   (paired_cons pairing _ _ (paired_required pairing [49, 53, 49] record.leavesQty (by decide) (by decide))
                                    (paired_cons pairing _ _ (paired_optional pairing [50, 51, 54] record.yield (by decide) (by decide))
                                     (paired_cons pairing _ _ (paired_optional pairing [51, 56, 49] record.grossTradeAmt (by decide) (by decide))
                                      (paired_cons pairing _ _ (paired_optional pairing [56, 56, 48] record.trdMatchID (by decide) (by decide))
                                       (paired_cons pairing _ _ (paired_optional pairing [49, 48, 53, 55] record.aggressorIndicator (by decide) (by decide))
                                        (paired_cons pairing _ _ (paired_optional pairing [49, 49, 51, 56] record.displayQty (by decide) (by decide))
                                         (paired_cons pairing _ _ (paired_optional pairing [53, 50, 56] record.orderCapacity (by decide) (by decide))
                                          (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
                                           (paired_cons pairing _ _ (paired_optional pairing [55, 55] record.positionEffect (by decide) (by decide))
                                            (paired_cons pairing _ _ (paired_optional pairing [55, 57, 55] record.copyMsgIndicator (by decide) (by decide))
                                             (paired_cons pairing _ _ (paired_optional pairing [50, 50] record.securityIDSource (by decide) (by decide))
                                              (paired_cons pairing _ _ (paired_optional pairing [49, 54, 55] record.securityType (by decide) (by decide))
                                               (paired_cons pairing _ _ (paired_optional pairing [52, 54, 49] record.cFICode (by decide) (by decide))
                                                (paired_cons pairing _ _ (paired_optional pairing [50, 49] record.handlInst (by decide) (by decide))
                                                 (paired_cons pairing _ _ (paired_optional pairing [51, 48] record.lastMkt (by decide) (by decide))
                                                  (paired_cons pairing _ _ (paired_optional pairing [56, 53, 49] record.lastLiquidityInd (by decide) (by decide))
                                                   (paired_cons pairing _ _ (paired_optional pairing [49, 53] record.currency (by decide) (by decide))
                                                    (paired_none pairing))))))))))))))))))))))))))))))))))))))))))))))))))

structure OrderCancelReject where
  clOrdID : Terminated 1  -- tag 11
  orderID : Terminated 1  -- tag 37
  ordStatus : Terminated 1  -- tag 39
  origClOrdID : Option (Terminated 1)  -- tag 41
  transactTime : Terminated 1  -- tag 60
  cxlRejReason : Terminated 1  -- tag 102
  cxlRejResponseTo : Terminated 1  -- tag 434
  text : Option (Terminated 1)  -- tag 58
  account : Option (Terminated 1)  -- tag 1

def OrderCancelReject.parts (record : OrderCancelReject) : List Part :=
  [Part.required [49, 49] record.clOrdID,
   Part.required [51, 55] record.orderID,
   Part.required [51, 57] record.ordStatus,
   Part.optional [52, 49] record.origClOrdID,
   Part.required [54, 48] record.transactTime,
   Part.required [49, 48, 50] record.cxlRejReason,
   Part.required [52, 51, 52] record.cxlRejResponseTo,
   Part.optional [53, 56] record.text,
   Part.optional [49] record.account]

def OrderCancelReject.tags : List (List (List UInt8)) :=
  [[[49, 49]], [[51, 55]], [[51, 57]], [[52, 49]], [[54, 48]], [[49, 48, 50]], [[52, 51, 52]], [[53, 56]], [[49]]]

theorem OrderCancelReject.shape (record : OrderCancelReject) : record.parts.map Part.tags = OrderCancelReject.tags := rfl

def OrderCancelReject.decode (tokens : List Token) : Option OrderCancelReject := do
  let clOrdID ← readRequired [49, 49] tokens
  let orderID ← readRequired [51, 55] tokens
  let ordStatus ← readRequired [51, 57] tokens
  let origClOrdID ← readOptional [52, 49] tokens
  let transactTime ← readRequired [54, 48] tokens
  let cxlRejReason ← readRequired [49, 48, 50] tokens
  let cxlRejResponseTo ← readRequired [52, 51, 52] tokens
  let text ← readOptional [53, 56] tokens
  let account ← readOptional [49] tokens
  pure { clOrdID, orderID, ordStatus, origClOrdID, transactTime, cxlRejReason, cxlRejResponseTo, text, account }

theorem OrderCancelReject.decode_agrees (record : OrderCancelReject) (tokens : List Token)
    (agrees : ∀ tags ∈ OrderCancelReject.tags, select tags tokens = select tags (encodeParts record.parts)) :
    OrderCancelReject.decode tokens = some record := by
  have distinct : OrderCancelReject.tags.flatten.Nodup := by decide +kernel
  have clOrdID := readRequired_part [49, 49] record.clOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have orderID := readRequired_part [51, 55] record.orderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have ordStatus := readRequired_part [51, 57] record.ordStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have origClOrdID := readOptional_part [52, 49] record.origClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have cxlRejReason := readRequired_part [49, 48, 50] record.cxlRejReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have cxlRejResponseTo := readRequired_part [52, 51, 52] record.cxlRejResponseTo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  simp only [OrderCancelReject.decode, clOrdID, orderID, ordStatus, origClOrdID, transactTime, cxlRejReason, cxlRejResponseTo, text, account, some_bind] <;> rfl

theorem OrderCancelReject.taken (record : OrderCancelReject) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [51, 55] record.orderID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [51, 57] record.ordStatus (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [52, 49] record.origClOrdID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [49, 48, 50] record.cxlRejReason (by decide) (by decide))
        (paired_cons pairing _ _ (paired_required pairing [52, 51, 52] record.cxlRejResponseTo (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
           (paired_none pairing)))))))))

structure NoSides where
  side : Terminated 1  -- tag 54
  noPartyIDs : List NoPartyIDs  -- tag 453
  account : Option (Terminated 1)  -- tag 1

def NoSides.parts (record : NoSides) : List Part :=
  [Part.required [53, 52] record.side,
   Part.group [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within record.noPartyIDs,
   Part.optional [49] record.account]

def NoSides.tags : List (List (List UInt8)) :=
  [[[53, 52]], [52, 53, 51] :: NoPartyIDs.members, [[49]]]

theorem NoSides.shape (record : NoSides) : record.parts.map Part.tags = NoSides.tags := rfl

def NoSides.decode (tokens : List Token) : Option NoSides := do
  let side ← readRequired [53, 52] tokens
  let noPartyIDs ← readGroup [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.decode tokens
  let account ← readOptional [49] tokens
  pure { side, noPartyIDs, account }

theorem NoSides.decode_agrees (record : NoSides) (tokens : List Token)
    (agrees : ∀ tags ∈ NoSides.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoSides.decode tokens = some record := by
  have distinct : NoSides.tags.flatten.Nodup := by decide +kernel
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have noPartyIDs := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within NoPartyIDs.decode NoPartyIDs.decode_encode NoPartyIDs.led record.noPartyIDs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  simp only [NoSides.decode, side, noPartyIDs, account, some_bind] <;> rfl

theorem NoSides.taken (record : NoSides) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
   (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within (by decide) (by decide) NoPartyIDs.taken record.noPartyIDs)
    (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
     (paired_none pairing)))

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
  execID : Option (Terminated 1)  -- tag 17
  tradeReportTransType : Option (Terminated 1)  -- tag 487
  tradeReportType : Option (Terminated 1)  -- tag 856
  trdType : Option (Terminated 1)  -- tag 828
  execType : Option (Terminated 1)  -- tag 150
  tradeReportRefID : Option (Terminated 1)  -- tag 572
  matchStatus : Option (Terminated 1)  -- tag 573
  matchType : Option (Terminated 1)  -- tag 574
  symbol : Terminated 1  -- tag 55
  securitySubType : Option (Terminated 1)  -- tag 762
  currency : Option (Terminated 1)  -- tag 15
  yield : Option (Terminated 1)  -- tag 236
  lastPx : Option (Terminated 1)  -- tag 31
  lastQty : Terminated 1  -- tag 32
  transactTime : Option (Terminated 1)  -- tag 60
  timeToExpiration : Option (Terminated 1)  -- tag 1189
  settlDate : Option (Terminated 1)  -- tag 64
  tradeDate : Option (Terminated 1)  -- tag 75
  grossTradeAmt : Option (Terminated 1)  -- tag 381
  trdMatchID : Option (Terminated 1)  -- tag 880
  noSides : List NoSides  -- tag 552
  copyMsgIndicator : Option (Terminated 1)  -- tag 797

def TradeCaptureReport.parts (record : TradeCaptureReport) : List Part :=
  [Part.required [53, 55, 49] record.tradeReportID,
   Part.optional [49, 55] record.execID,
   Part.optional [52, 56, 55] record.tradeReportTransType,
   Part.optional [56, 53, 54] record.tradeReportType,
   Part.optional [56, 50, 56] record.trdType,
   Part.optional [49, 53, 48] record.execType,
   Part.optional [53, 55, 50] record.tradeReportRefID,
   Part.optional [53, 55, 51] record.matchStatus,
   Part.optional [53, 55, 52] record.matchType,
   Part.required [53, 53] record.symbol,
   Part.optional [55, 54, 50] record.securitySubType,
   Part.optional [49, 53] record.currency,
   Part.optional [50, 51, 54] record.yield,
   Part.optional [51, 49] record.lastPx,
   Part.required [51, 50] record.lastQty,
   Part.optional [54, 48] record.transactTime,
   Part.optional [49, 49, 56, 57] record.timeToExpiration,
   Part.optional [54, 52] record.settlDate,
   Part.optional [55, 53] record.tradeDate,
   Part.optional [51, 56, 49] record.grossTradeAmt,
   Part.optional [56, 56, 48] record.trdMatchID,
   Part.group [53, 53, 50] NoSides.members NoSides.encode NoSides.within record.noSides,
   Part.optional [55, 57, 55] record.copyMsgIndicator]

def TradeCaptureReport.tags : List (List (List UInt8)) :=
  [[[53, 55, 49]], [[49, 55]], [[52, 56, 55]], [[56, 53, 54]], [[56, 50, 56]], [[49, 53, 48]], [[53, 55, 50]], [[53, 55, 51]], [[53, 55, 52]], [[53, 53]], [[55, 54, 50]], [[49, 53]], [[50, 51, 54]], [[51, 49]], [[51, 50]], [[54, 48]], [[49, 49, 56, 57]], [[54, 52]], [[55, 53]], [[51, 56, 49]], [[56, 56, 48]], [53, 53, 50] :: NoSides.members, [[55, 57, 55]]]

theorem TradeCaptureReport.shape (record : TradeCaptureReport) : record.parts.map Part.tags = TradeCaptureReport.tags := rfl

def TradeCaptureReport.decode (tokens : List Token) : Option TradeCaptureReport := do
  let tradeReportID ← readRequired [53, 55, 49] tokens
  let execID ← readOptional [49, 55] tokens
  let tradeReportTransType ← readOptional [52, 56, 55] tokens
  let tradeReportType ← readOptional [56, 53, 54] tokens
  let trdType ← readOptional [56, 50, 56] tokens
  let execType ← readOptional [49, 53, 48] tokens
  let tradeReportRefID ← readOptional [53, 55, 50] tokens
  let matchStatus ← readOptional [53, 55, 51] tokens
  let matchType ← readOptional [53, 55, 52] tokens
  let symbol ← readRequired [53, 53] tokens
  let securitySubType ← readOptional [55, 54, 50] tokens
  let currency ← readOptional [49, 53] tokens
  let yield ← readOptional [50, 51, 54] tokens
  let lastPx ← readOptional [51, 49] tokens
  let lastQty ← readRequired [51, 50] tokens
  let transactTime ← readOptional [54, 48] tokens
  let timeToExpiration ← readOptional [49, 49, 56, 57] tokens
  let settlDate ← readOptional [54, 52] tokens
  let tradeDate ← readOptional [55, 53] tokens
  let grossTradeAmt ← readOptional [51, 56, 49] tokens
  let trdMatchID ← readOptional [56, 56, 48] tokens
  let noSides ← readGroup [53, 53, 50] [53, 52] NoSides.members NoSides.decode tokens
  let copyMsgIndicator ← readOptional [55, 57, 55] tokens
  pure { tradeReportID, execID, tradeReportTransType, tradeReportType, trdType, execType, tradeReportRefID, matchStatus, matchType, symbol, securitySubType, currency, yield, lastPx, lastQty, transactTime, timeToExpiration, settlDate, tradeDate, grossTradeAmt, trdMatchID, noSides, copyMsgIndicator }

theorem TradeCaptureReport.decode_agrees (record : TradeCaptureReport) (tokens : List Token)
    (agrees : ∀ tags ∈ TradeCaptureReport.tags, select tags tokens = select tags (encodeParts record.parts)) :
    TradeCaptureReport.decode tokens = some record := by
  have distinct : TradeCaptureReport.tags.flatten.Nodup := by decide +kernel
  have tradeReportID := readRequired_part [53, 55, 49] record.tradeReportID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have execID := readOptional_part [49, 55] record.execID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have tradeReportTransType := readOptional_part [52, 56, 55] record.tradeReportTransType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have tradeReportType := readOptional_part [56, 53, 54] record.tradeReportType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have trdType := readOptional_part [56, 50, 56] record.trdType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have execType := readOptional_part [49, 53, 48] record.execType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have tradeReportRefID := readOptional_part [53, 55, 50] record.tradeReportRefID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have matchStatus := readOptional_part [53, 55, 51] record.matchStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have matchType := readOptional_part [53, 55, 52] record.matchType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have securitySubType := readOptional_part [55, 54, 50] record.securitySubType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have currency := readOptional_part [49, 53] record.currency tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have yield := readOptional_part [50, 51, 54] record.yield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have lastPx := readOptional_part [51, 49] record.lastPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have lastQty := readRequired_part [51, 50] record.lastQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have transactTime := readOptional_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have timeToExpiration := readOptional_part [49, 49, 56, 57] record.timeToExpiration tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have settlDate := readOptional_part [54, 52] record.settlDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have tradeDate := readOptional_part [55, 53] record.tradeDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have grossTradeAmt := readOptional_part [51, 56, 49] record.grossTradeAmt tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have trdMatchID := readOptional_part [56, 56, 48] record.trdMatchID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have noSides := readGroup_part [53, 53, 50] [53, 52] NoSides.members NoSides.encode NoSides.within NoSides.decode NoSides.decode_encode NoSides.led record.noSides tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have copyMsgIndicator := readOptional_part [55, 57, 55] record.copyMsgIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  simp only [TradeCaptureReport.decode, tradeReportID, execID, tradeReportTransType, tradeReportType, trdType, execType, tradeReportRefID, matchStatus, matchType, symbol, securitySubType, currency, yield, lastPx, lastQty, transactTime, timeToExpiration, settlDate, tradeDate, grossTradeAmt, trdMatchID, noSides, copyMsgIndicator, some_bind] <;> rfl

theorem TradeCaptureReport.taken (record : TradeCaptureReport) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 55, 49] record.tradeReportID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49, 55] record.execID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [52, 56, 55] record.tradeReportTransType (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [56, 53, 54] record.tradeReportType (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [56, 50, 56] record.trdType (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [49, 53, 48] record.execType (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [53, 55, 50] record.tradeReportRefID (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [53, 55, 51] record.matchStatus (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [53, 55, 52] record.matchType (by decide) (by decide))
           (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [55, 54, 50] record.securitySubType (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [49, 53] record.currency (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [50, 51, 54] record.yield (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [51, 49] record.lastPx (by decide) (by decide))
                (paired_cons pairing _ _ (paired_required pairing [51, 50] record.lastQty (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [54, 48] record.transactTime (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [49, 49, 56, 57] record.timeToExpiration (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [54, 52] record.settlDate (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [55, 53] record.tradeDate (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [51, 56, 49] record.grossTradeAmt (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [56, 56, 48] record.trdMatchID (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_group pairing [53, 53, 50] NoSides.members NoSides.encode NoSides.within (by decide) (by decide) NoSides.taken record.noSides)
                        (paired_cons pairing _ _ (paired_optional pairing [55, 57, 55] record.copyMsgIndicator (by decide) (by decide))
                         (paired_none pairing)))))))))))))))))))))))

structure TradeCaptureReportAck where
  tradeReportID : Terminated 1  -- tag 571
  tradeReportTransType : Option (Terminated 1)  -- tag 487
  tradeReportType : Option (Terminated 1)  -- tag 856
  trdRptStatus : Option (Terminated 1)  -- tag 939
  execID : Option (Terminated 1)  -- tag 17
  transactTime : Option (Terminated 1)  -- tag 60
  tradeReportRejectReason : Option (Terminated 1)  -- tag 751
  tradeReportRefID : Option (Terminated 1)  -- tag 572
  text : Option (Terminated 1)  -- tag 58

def TradeCaptureReportAck.parts (record : TradeCaptureReportAck) : List Part :=
  [Part.required [53, 55, 49] record.tradeReportID,
   Part.optional [52, 56, 55] record.tradeReportTransType,
   Part.optional [56, 53, 54] record.tradeReportType,
   Part.optional [57, 51, 57] record.trdRptStatus,
   Part.optional [49, 55] record.execID,
   Part.optional [54, 48] record.transactTime,
   Part.optional [55, 53, 49] record.tradeReportRejectReason,
   Part.optional [53, 55, 50] record.tradeReportRefID,
   Part.optional [53, 56] record.text]

def TradeCaptureReportAck.tags : List (List (List UInt8)) :=
  [[[53, 55, 49]], [[52, 56, 55]], [[56, 53, 54]], [[57, 51, 57]], [[49, 55]], [[54, 48]], [[55, 53, 49]], [[53, 55, 50]], [[53, 56]]]

theorem TradeCaptureReportAck.shape (record : TradeCaptureReportAck) : record.parts.map Part.tags = TradeCaptureReportAck.tags := rfl

def TradeCaptureReportAck.decode (tokens : List Token) : Option TradeCaptureReportAck := do
  let tradeReportID ← readRequired [53, 55, 49] tokens
  let tradeReportTransType ← readOptional [52, 56, 55] tokens
  let tradeReportType ← readOptional [56, 53, 54] tokens
  let trdRptStatus ← readOptional [57, 51, 57] tokens
  let execID ← readOptional [49, 55] tokens
  let transactTime ← readOptional [54, 48] tokens
  let tradeReportRejectReason ← readOptional [55, 53, 49] tokens
  let tradeReportRefID ← readOptional [53, 55, 50] tokens
  let text ← readOptional [53, 56] tokens
  pure { tradeReportID, tradeReportTransType, tradeReportType, trdRptStatus, execID, transactTime, tradeReportRejectReason, tradeReportRefID, text }

theorem TradeCaptureReportAck.decode_agrees (record : TradeCaptureReportAck) (tokens : List Token)
    (agrees : ∀ tags ∈ TradeCaptureReportAck.tags, select tags tokens = select tags (encodeParts record.parts)) :
    TradeCaptureReportAck.decode tokens = some record := by
  have distinct : TradeCaptureReportAck.tags.flatten.Nodup := by decide +kernel
  have tradeReportID := readRequired_part [53, 55, 49] record.tradeReportID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have tradeReportTransType := readOptional_part [52, 56, 55] record.tradeReportTransType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have tradeReportType := readOptional_part [56, 53, 54] record.tradeReportType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have trdRptStatus := readOptional_part [57, 51, 57] record.trdRptStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have execID := readOptional_part [49, 55] record.execID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have transactTime := readOptional_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have tradeReportRejectReason := readOptional_part [55, 53, 49] record.tradeReportRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have tradeReportRefID := readOptional_part [53, 55, 50] record.tradeReportRefID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  simp only [TradeCaptureReportAck.decode, tradeReportID, tradeReportTransType, tradeReportType, trdRptStatus, execID, transactTime, tradeReportRejectReason, tradeReportRefID, text, some_bind] <;> rfl

theorem TradeCaptureReportAck.taken (record : TradeCaptureReportAck) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 55, 49] record.tradeReportID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [52, 56, 55] record.tradeReportTransType (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [56, 53, 54] record.tradeReportType (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [57, 51, 57] record.trdRptStatus (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [49, 55] record.execID (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [54, 48] record.transactTime (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [55, 53, 49] record.tradeReportRejectReason (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [53, 55, 50] record.tradeReportRefID (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
           (paired_none pairing)))))))))

structure NoQuoteEntriesAck where
  quoteEntryID : Terminated 1  -- tag 299
  symbol : Terminated 1  -- tag 55
  securitySubType : Option (Terminated 1)  -- tag 762
  bidPx : Option (Terminated 1)  -- tag 132
  offerPx : Option (Terminated 1)  -- tag 133
  bidSize : Option (Terminated 1)  -- tag 134
  offerSize : Option (Terminated 1)  -- tag 135
  quoteEntryStatus : Option (Terminated 1)  -- tag 1167
  quoteEntryRejectReason : Option (Terminated 1)  -- tag 368

def NoQuoteEntriesAck.parts (record : NoQuoteEntriesAck) : List Part :=
  [Part.required [50, 57, 57] record.quoteEntryID,
   Part.required [53, 53] record.symbol,
   Part.optional [55, 54, 50] record.securitySubType,
   Part.optional [49, 51, 50] record.bidPx,
   Part.optional [49, 51, 51] record.offerPx,
   Part.optional [49, 51, 52] record.bidSize,
   Part.optional [49, 51, 53] record.offerSize,
   Part.optional [49, 49, 54, 55] record.quoteEntryStatus,
   Part.optional [51, 54, 56] record.quoteEntryRejectReason]

def NoQuoteEntriesAck.tags : List (List (List UInt8)) :=
  [[[50, 57, 57]], [[53, 53]], [[55, 54, 50]], [[49, 51, 50]], [[49, 51, 51]], [[49, 51, 52]], [[49, 51, 53]], [[49, 49, 54, 55]], [[51, 54, 56]]]

theorem NoQuoteEntriesAck.shape (record : NoQuoteEntriesAck) : record.parts.map Part.tags = NoQuoteEntriesAck.tags := rfl

def NoQuoteEntriesAck.decode (tokens : List Token) : Option NoQuoteEntriesAck := do
  let quoteEntryID ← readRequired [50, 57, 57] tokens
  let symbol ← readRequired [53, 53] tokens
  let securitySubType ← readOptional [55, 54, 50] tokens
  let bidPx ← readOptional [49, 51, 50] tokens
  let offerPx ← readOptional [49, 51, 51] tokens
  let bidSize ← readOptional [49, 51, 52] tokens
  let offerSize ← readOptional [49, 51, 53] tokens
  let quoteEntryStatus ← readOptional [49, 49, 54, 55] tokens
  let quoteEntryRejectReason ← readOptional [51, 54, 56] tokens
  pure { quoteEntryID, symbol, securitySubType, bidPx, offerPx, bidSize, offerSize, quoteEntryStatus, quoteEntryRejectReason }

theorem NoQuoteEntriesAck.decode_agrees (record : NoQuoteEntriesAck) (tokens : List Token)
    (agrees : ∀ tags ∈ NoQuoteEntriesAck.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoQuoteEntriesAck.decode tokens = some record := by
  have distinct : NoQuoteEntriesAck.tags.flatten.Nodup := by decide +kernel
  have quoteEntryID := readRequired_part [50, 57, 57] record.quoteEntryID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have securitySubType := readOptional_part [55, 54, 50] record.securitySubType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have bidPx := readOptional_part [49, 51, 50] record.bidPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have offerPx := readOptional_part [49, 51, 51] record.offerPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have bidSize := readOptional_part [49, 51, 52] record.bidSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have offerSize := readOptional_part [49, 51, 53] record.offerSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have quoteEntryStatus := readOptional_part [49, 49, 54, 55] record.quoteEntryStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have quoteEntryRejectReason := readOptional_part [51, 54, 56] record.quoteEntryRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  simp only [NoQuoteEntriesAck.decode, quoteEntryID, symbol, securitySubType, bidPx, offerPx, bidSize, offerSize, quoteEntryStatus, quoteEntryRejectReason, some_bind] <;> rfl

theorem NoQuoteEntriesAck.taken (record : NoQuoteEntriesAck) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [50, 57, 57] record.quoteEntryID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [55, 54, 50] record.securitySubType (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [49, 51, 50] record.bidPx (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [49, 51, 51] record.offerPx (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [49, 51, 52] record.bidSize (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [49, 51, 53] record.offerSize (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [49, 49, 54, 55] record.quoteEntryStatus (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [51, 54, 56] record.quoteEntryRejectReason (by decide) (by decide))
           (paired_none pairing)))))))))

def NoQuoteEntriesAck.members : List (List UInt8) := NoQuoteEntriesAck.tags.flatten

def NoQuoteEntriesAck.encode (entry : NoQuoteEntriesAck) : List Token := encodeParts entry.parts

theorem NoQuoteEntriesAck.decode_encode (entry : NoQuoteEntriesAck) : NoQuoteEntriesAck.decode entry.encode = some entry :=
  NoQuoteEntriesAck.decode_agrees entry _ (fun _ _ => rfl)

theorem NoQuoteEntriesAck.within (entry : NoQuoteEntriesAck) : ∀ token ∈ entry.encode, token.tag ∈ NoQuoteEntriesAck.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoQuoteEntriesAck.shape] at this

theorem NoQuoteEntriesAck.led (entry : NoQuoteEntriesAck) : Lead [50, 57, 57] entry.encode :=
  lead_parts [50, 57, 57] entry.quoteEntryID _ NoQuoteEntriesAck.tags.tail rfl (by decide +kernel)

structure NoQuoteSetsAck where
  quoteSetID : Terminated 1  -- tag 302
  totNoQuoteEntries : Option (Terminated 1)  -- tag 304
  noQuoteEntriesAck : List NoQuoteEntriesAck  -- tag 295

def NoQuoteSetsAck.parts (record : NoQuoteSetsAck) : List Part :=
  [Part.required [51, 48, 50] record.quoteSetID,
   Part.optional [51, 48, 52] record.totNoQuoteEntries,
   Part.group [50, 57, 53] NoQuoteEntriesAck.members NoQuoteEntriesAck.encode NoQuoteEntriesAck.within record.noQuoteEntriesAck]

def NoQuoteSetsAck.tags : List (List (List UInt8)) :=
  [[[51, 48, 50]], [[51, 48, 52]], [50, 57, 53] :: NoQuoteEntriesAck.members]

theorem NoQuoteSetsAck.shape (record : NoQuoteSetsAck) : record.parts.map Part.tags = NoQuoteSetsAck.tags := rfl

def NoQuoteSetsAck.decode (tokens : List Token) : Option NoQuoteSetsAck := do
  let quoteSetID ← readRequired [51, 48, 50] tokens
  let totNoQuoteEntries ← readOptional [51, 48, 52] tokens
  let noQuoteEntriesAck ← readGroup [50, 57, 53] [50, 57, 57] NoQuoteEntriesAck.members NoQuoteEntriesAck.decode tokens
  pure { quoteSetID, totNoQuoteEntries, noQuoteEntriesAck }

theorem NoQuoteSetsAck.decode_agrees (record : NoQuoteSetsAck) (tokens : List Token)
    (agrees : ∀ tags ∈ NoQuoteSetsAck.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoQuoteSetsAck.decode tokens = some record := by
  have distinct : NoQuoteSetsAck.tags.flatten.Nodup := by decide +kernel
  have quoteSetID := readRequired_part [51, 48, 50] record.quoteSetID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have totNoQuoteEntries := readOptional_part [51, 48, 52] record.totNoQuoteEntries tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have noQuoteEntriesAck := readGroup_part [50, 57, 53] [50, 57, 57] NoQuoteEntriesAck.members NoQuoteEntriesAck.encode NoQuoteEntriesAck.within NoQuoteEntriesAck.decode NoQuoteEntriesAck.decode_encode NoQuoteEntriesAck.led record.noQuoteEntriesAck tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  simp only [NoQuoteSetsAck.decode, quoteSetID, totNoQuoteEntries, noQuoteEntriesAck, some_bind] <;> rfl

theorem NoQuoteSetsAck.taken (record : NoQuoteSetsAck) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [51, 48, 50] record.quoteSetID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [51, 48, 52] record.totNoQuoteEntries (by decide) (by decide))
    (paired_cons pairing _ _ (paired_group pairing [50, 57, 53] NoQuoteEntriesAck.members NoQuoteEntriesAck.encode NoQuoteEntriesAck.within (by decide) (by decide) NoQuoteEntriesAck.taken record.noQuoteEntriesAck)
     (paired_none pairing)))

def NoQuoteSetsAck.members : List (List UInt8) := NoQuoteSetsAck.tags.flatten

def NoQuoteSetsAck.encode (entry : NoQuoteSetsAck) : List Token := encodeParts entry.parts

theorem NoQuoteSetsAck.decode_encode (entry : NoQuoteSetsAck) : NoQuoteSetsAck.decode entry.encode = some entry :=
  NoQuoteSetsAck.decode_agrees entry _ (fun _ _ => rfl)

theorem NoQuoteSetsAck.within (entry : NoQuoteSetsAck) : ∀ token ∈ entry.encode, token.tag ∈ NoQuoteSetsAck.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoQuoteSetsAck.shape] at this

theorem NoQuoteSetsAck.led (entry : NoQuoteSetsAck) : Lead [51, 48, 50] entry.encode :=
  lead_parts [51, 48, 50] entry.quoteSetID _ NoQuoteSetsAck.tags.tail rfl (by decide +kernel)

structure MassQuoteAcknowledgement where
  quoteID : Terminated 1  -- tag 117
  quoteStatus : Option (Terminated 1)  -- tag 297
  quoteRejectReason : Option (Terminated 1)  -- tag 300
  account : Option (Terminated 1)  -- tag 1
  text : Option (Terminated 1)  -- tag 58
  noPartyIDs : List NoPartyIDs  -- tag 453
  noQuoteSetsAck : List NoQuoteSetsAck  -- tag 296

def MassQuoteAcknowledgement.parts (record : MassQuoteAcknowledgement) : List Part :=
  [Part.required [49, 49, 55] record.quoteID,
   Part.optional [50, 57, 55] record.quoteStatus,
   Part.optional [51, 48, 48] record.quoteRejectReason,
   Part.optional [49] record.account,
   Part.optional [53, 56] record.text,
   Part.group [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within record.noPartyIDs,
   Part.group [50, 57, 54] NoQuoteSetsAck.members NoQuoteSetsAck.encode NoQuoteSetsAck.within record.noQuoteSetsAck]

def MassQuoteAcknowledgement.tags : List (List (List UInt8)) :=
  [[[49, 49, 55]], [[50, 57, 55]], [[51, 48, 48]], [[49]], [[53, 56]], [52, 53, 51] :: NoPartyIDs.members, [50, 57, 54] :: NoQuoteSetsAck.members]

theorem MassQuoteAcknowledgement.shape (record : MassQuoteAcknowledgement) : record.parts.map Part.tags = MassQuoteAcknowledgement.tags := rfl

def MassQuoteAcknowledgement.decode (tokens : List Token) : Option MassQuoteAcknowledgement := do
  let quoteID ← readRequired [49, 49, 55] tokens
  let quoteStatus ← readOptional [50, 57, 55] tokens
  let quoteRejectReason ← readOptional [51, 48, 48] tokens
  let account ← readOptional [49] tokens
  let text ← readOptional [53, 56] tokens
  let noPartyIDs ← readGroup [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.decode tokens
  let noQuoteSetsAck ← readGroup [50, 57, 54] [51, 48, 50] NoQuoteSetsAck.members NoQuoteSetsAck.decode tokens
  pure { quoteID, quoteStatus, quoteRejectReason, account, text, noPartyIDs, noQuoteSetsAck }

theorem MassQuoteAcknowledgement.decode_agrees (record : MassQuoteAcknowledgement) (tokens : List Token)
    (agrees : ∀ tags ∈ MassQuoteAcknowledgement.tags, select tags tokens = select tags (encodeParts record.parts)) :
    MassQuoteAcknowledgement.decode tokens = some record := by
  have distinct : MassQuoteAcknowledgement.tags.flatten.Nodup := by decide +kernel
  have quoteID := readRequired_part [49, 49, 55] record.quoteID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have quoteStatus := readOptional_part [50, 57, 55] record.quoteStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have quoteRejectReason := readOptional_part [51, 48, 48] record.quoteRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have noPartyIDs := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within NoPartyIDs.decode NoPartyIDs.decode_encode NoPartyIDs.led record.noPartyIDs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have noQuoteSetsAck := readGroup_part [50, 57, 54] [51, 48, 50] NoQuoteSetsAck.members NoQuoteSetsAck.encode NoQuoteSetsAck.within NoQuoteSetsAck.decode NoQuoteSetsAck.decode_encode NoQuoteSetsAck.led record.noQuoteSetsAck tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  simp only [MassQuoteAcknowledgement.decode, quoteID, quoteStatus, quoteRejectReason, account, text, noPartyIDs, noQuoteSetsAck, some_bind] <;> rfl

theorem MassQuoteAcknowledgement.taken (record : MassQuoteAcknowledgement) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 49, 55] record.quoteID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [50, 57, 55] record.quoteStatus (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [51, 48, 48] record.quoteRejectReason (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
       (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within (by decide) (by decide) NoPartyIDs.taken record.noPartyIDs)
        (paired_cons pairing _ _ (paired_group pairing [50, 57, 54] NoQuoteSetsAck.members NoQuoteSetsAck.encode NoQuoteSetsAck.within (by decide) (by decide) NoQuoteSetsAck.taken record.noQuoteSetsAck)
         (paired_none pairing)))))))

structure NoRelatedSym where
  symbol : Terminated 1  -- tag 55
  securitySubType : Option (Terminated 1)  -- tag 762
  account : Option (Terminated 1)  -- tag 1
  side : Option (Terminated 1)  -- tag 54
  orderQty : Terminated 1  -- tag 38
  bidPx : Option (Terminated 1)  -- tag 132
  bidYield : Option (Terminated 1)  -- tag 632
  offerPx : Option (Terminated 1)  -- tag 133
  offerYield : Option (Terminated 1)  -- tag 634
  validUntilTime : Option (Terminated 1)  -- tag 62
  settlDate : Option (Terminated 1)  -- tag 64
  noPartyIDs : List NoPartyIDs  -- tag 453

def NoRelatedSym.parts (record : NoRelatedSym) : List Part :=
  [Part.required [53, 53] record.symbol,
   Part.optional [55, 54, 50] record.securitySubType,
   Part.optional [49] record.account,
   Part.optional [53, 52] record.side,
   Part.required [51, 56] record.orderQty,
   Part.optional [49, 51, 50] record.bidPx,
   Part.optional [54, 51, 50] record.bidYield,
   Part.optional [49, 51, 51] record.offerPx,
   Part.optional [54, 51, 52] record.offerYield,
   Part.optional [54, 50] record.validUntilTime,
   Part.optional [54, 52] record.settlDate,
   Part.group [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within record.noPartyIDs]

def NoRelatedSym.tags : List (List (List UInt8)) :=
  [[[53, 53]], [[55, 54, 50]], [[49]], [[53, 52]], [[51, 56]], [[49, 51, 50]], [[54, 51, 50]], [[49, 51, 51]], [[54, 51, 52]], [[54, 50]], [[54, 52]], [52, 53, 51] :: NoPartyIDs.members]

theorem NoRelatedSym.shape (record : NoRelatedSym) : record.parts.map Part.tags = NoRelatedSym.tags := rfl

def NoRelatedSym.decode (tokens : List Token) : Option NoRelatedSym := do
  let symbol ← readRequired [53, 53] tokens
  let securitySubType ← readOptional [55, 54, 50] tokens
  let account ← readOptional [49] tokens
  let side ← readOptional [53, 52] tokens
  let orderQty ← readRequired [51, 56] tokens
  let bidPx ← readOptional [49, 51, 50] tokens
  let bidYield ← readOptional [54, 51, 50] tokens
  let offerPx ← readOptional [49, 51, 51] tokens
  let offerYield ← readOptional [54, 51, 52] tokens
  let validUntilTime ← readOptional [54, 50] tokens
  let settlDate ← readOptional [54, 52] tokens
  let noPartyIDs ← readGroup [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.decode tokens
  pure { symbol, securitySubType, account, side, orderQty, bidPx, bidYield, offerPx, offerYield, validUntilTime, settlDate, noPartyIDs }

theorem NoRelatedSym.decode_agrees (record : NoRelatedSym) (tokens : List Token)
    (agrees : ∀ tags ∈ NoRelatedSym.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoRelatedSym.decode tokens = some record := by
  have distinct : NoRelatedSym.tags.flatten.Nodup := by decide +kernel
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have securitySubType := readOptional_part [55, 54, 50] record.securitySubType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have side := readOptional_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have orderQty := readRequired_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have bidPx := readOptional_part [49, 51, 50] record.bidPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have bidYield := readOptional_part [54, 51, 50] record.bidYield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have offerPx := readOptional_part [49, 51, 51] record.offerPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have offerYield := readOptional_part [54, 51, 52] record.offerYield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have validUntilTime := readOptional_part [54, 50] record.validUntilTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have settlDate := readOptional_part [54, 52] record.settlDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have noPartyIDs := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within NoPartyIDs.decode NoPartyIDs.decode_encode NoPartyIDs.led record.noPartyIDs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  simp only [NoRelatedSym.decode, symbol, securitySubType, account, side, orderQty, bidPx, bidYield, offerPx, offerYield, validUntilTime, settlDate, noPartyIDs, some_bind] <;> rfl

theorem NoRelatedSym.taken (record : NoRelatedSym) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [55, 54, 50] record.securitySubType (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [53, 52] record.side (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [51, 56] record.orderQty (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [49, 51, 50] record.bidPx (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [54, 51, 50] record.bidYield (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [49, 51, 51] record.offerPx (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [54, 51, 52] record.offerYield (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [54, 50] record.validUntilTime (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [54, 52] record.settlDate (by decide) (by decide))
             (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within (by decide) (by decide) NoPartyIDs.taken record.noPartyIDs)
              (paired_none pairing))))))))))))

def NoRelatedSym.members : List (List UInt8) := NoRelatedSym.tags.flatten

def NoRelatedSym.encode (entry : NoRelatedSym) : List Token := encodeParts entry.parts

theorem NoRelatedSym.decode_encode (entry : NoRelatedSym) : NoRelatedSym.decode entry.encode = some entry :=
  NoRelatedSym.decode_agrees entry _ (fun _ _ => rfl)

theorem NoRelatedSym.within (entry : NoRelatedSym) : ∀ token ∈ entry.encode, token.tag ∈ NoRelatedSym.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoRelatedSym.shape] at this

theorem NoRelatedSym.led (entry : NoRelatedSym) : Lead [53, 53] entry.encode :=
  lead_parts [53, 53] entry.symbol _ NoRelatedSym.tags.tail rfl (by decide +kernel)

structure QuoteRequest where
  quoteReqID : Terminated 1  -- tag 131
  noRelatedSym : List NoRelatedSym  -- tag 146

def QuoteRequest.parts (record : QuoteRequest) : List Part :=
  [Part.required [49, 51, 49] record.quoteReqID,
   Part.group [49, 52, 54] NoRelatedSym.members NoRelatedSym.encode NoRelatedSym.within record.noRelatedSym]

def QuoteRequest.tags : List (List (List UInt8)) :=
  [[[49, 51, 49]], [49, 52, 54] :: NoRelatedSym.members]

theorem QuoteRequest.shape (record : QuoteRequest) : record.parts.map Part.tags = QuoteRequest.tags := rfl

def QuoteRequest.decode (tokens : List Token) : Option QuoteRequest := do
  let quoteReqID ← readRequired [49, 51, 49] tokens
  let noRelatedSym ← readGroup [49, 52, 54] [53, 53] NoRelatedSym.members NoRelatedSym.decode tokens
  pure { quoteReqID, noRelatedSym }

theorem QuoteRequest.decode_agrees (record : QuoteRequest) (tokens : List Token)
    (agrees : ∀ tags ∈ QuoteRequest.tags, select tags tokens = select tags (encodeParts record.parts)) :
    QuoteRequest.decode tokens = some record := by
  have distinct : QuoteRequest.tags.flatten.Nodup := by decide +kernel
  have quoteReqID := readRequired_part [49, 51, 49] record.quoteReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have noRelatedSym := readGroup_part [49, 52, 54] [53, 53] NoRelatedSym.members NoRelatedSym.encode NoRelatedSym.within NoRelatedSym.decode NoRelatedSym.decode_encode NoRelatedSym.led record.noRelatedSym tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [QuoteRequest.decode, quoteReqID, noRelatedSym, some_bind] <;> rfl

theorem QuoteRequest.taken (record : QuoteRequest) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 51, 49] record.quoteReqID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_group pairing [49, 52, 54] NoRelatedSym.members NoRelatedSym.encode NoRelatedSym.within (by decide) (by decide) NoRelatedSym.taken record.noRelatedSym)
    (paired_none pairing))

structure NoRelatedSymReject where
  symbol : Terminated 1  -- tag 55
  securitySubType : Option (Terminated 1)  -- tag 762

def NoRelatedSymReject.parts (record : NoRelatedSymReject) : List Part :=
  [Part.required [53, 53] record.symbol,
   Part.optional [55, 54, 50] record.securitySubType]

def NoRelatedSymReject.tags : List (List (List UInt8)) :=
  [[[53, 53]], [[55, 54, 50]]]

theorem NoRelatedSymReject.shape (record : NoRelatedSymReject) : record.parts.map Part.tags = NoRelatedSymReject.tags := rfl

def NoRelatedSymReject.decode (tokens : List Token) : Option NoRelatedSymReject := do
  let symbol ← readRequired [53, 53] tokens
  let securitySubType ← readOptional [55, 54, 50] tokens
  pure { symbol, securitySubType }

theorem NoRelatedSymReject.decode_agrees (record : NoRelatedSymReject) (tokens : List Token)
    (agrees : ∀ tags ∈ NoRelatedSymReject.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoRelatedSymReject.decode tokens = some record := by
  have distinct : NoRelatedSymReject.tags.flatten.Nodup := by decide +kernel
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have securitySubType := readOptional_part [55, 54, 50] record.securitySubType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [NoRelatedSymReject.decode, symbol, securitySubType, some_bind] <;> rfl

theorem NoRelatedSymReject.taken (record : NoRelatedSymReject) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [55, 54, 50] record.securitySubType (by decide) (by decide))
    (paired_none pairing))

def NoRelatedSymReject.members : List (List UInt8) := NoRelatedSymReject.tags.flatten

def NoRelatedSymReject.encode (entry : NoRelatedSymReject) : List Token := encodeParts entry.parts

theorem NoRelatedSymReject.decode_encode (entry : NoRelatedSymReject) : NoRelatedSymReject.decode entry.encode = some entry :=
  NoRelatedSymReject.decode_agrees entry _ (fun _ _ => rfl)

theorem NoRelatedSymReject.within (entry : NoRelatedSymReject) : ∀ token ∈ entry.encode, token.tag ∈ NoRelatedSymReject.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoRelatedSymReject.shape] at this

theorem NoRelatedSymReject.led (entry : NoRelatedSymReject) : Lead [53, 53] entry.encode :=
  lead_parts [53, 53] entry.symbol _ NoRelatedSymReject.tags.tail rfl (by decide +kernel)

structure QuoteRequestReject where
  quoteReqID : Terminated 1  -- tag 131
  quoteRequestRejectReason : Terminated 1  -- tag 658
  noRelatedSymReject : List NoRelatedSymReject  -- tag 146
  text : Option (Terminated 1)  -- tag 58

def QuoteRequestReject.parts (record : QuoteRequestReject) : List Part :=
  [Part.required [49, 51, 49] record.quoteReqID,
   Part.required [54, 53, 56] record.quoteRequestRejectReason,
   Part.group [49, 52, 54] NoRelatedSymReject.members NoRelatedSymReject.encode NoRelatedSymReject.within record.noRelatedSymReject,
   Part.optional [53, 56] record.text]

def QuoteRequestReject.tags : List (List (List UInt8)) :=
  [[[49, 51, 49]], [[54, 53, 56]], [49, 52, 54] :: NoRelatedSymReject.members, [[53, 56]]]

theorem QuoteRequestReject.shape (record : QuoteRequestReject) : record.parts.map Part.tags = QuoteRequestReject.tags := rfl

def QuoteRequestReject.decode (tokens : List Token) : Option QuoteRequestReject := do
  let quoteReqID ← readRequired [49, 51, 49] tokens
  let quoteRequestRejectReason ← readRequired [54, 53, 56] tokens
  let noRelatedSymReject ← readGroup [49, 52, 54] [53, 53] NoRelatedSymReject.members NoRelatedSymReject.decode tokens
  let text ← readOptional [53, 56] tokens
  pure { quoteReqID, quoteRequestRejectReason, noRelatedSymReject, text }

theorem QuoteRequestReject.decode_agrees (record : QuoteRequestReject) (tokens : List Token)
    (agrees : ∀ tags ∈ QuoteRequestReject.tags, select tags tokens = select tags (encodeParts record.parts)) :
    QuoteRequestReject.decode tokens = some record := by
  have distinct : QuoteRequestReject.tags.flatten.Nodup := by decide +kernel
  have quoteReqID := readRequired_part [49, 51, 49] record.quoteReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have quoteRequestRejectReason := readRequired_part [54, 53, 56] record.quoteRequestRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have noRelatedSymReject := readGroup_part [49, 52, 54] [53, 53] NoRelatedSymReject.members NoRelatedSymReject.encode NoRelatedSymReject.within NoRelatedSymReject.decode NoRelatedSymReject.decode_encode NoRelatedSymReject.led record.noRelatedSymReject tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  simp only [QuoteRequestReject.decode, quoteReqID, quoteRequestRejectReason, noRelatedSymReject, text, some_bind] <;> rfl

theorem QuoteRequestReject.taken (record : QuoteRequestReject) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 51, 49] record.quoteReqID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [54, 53, 56] record.quoteRequestRejectReason (by decide) (by decide))
    (paired_cons pairing _ _ (paired_group pairing [49, 52, 54] NoRelatedSymReject.members NoRelatedSymReject.encode NoRelatedSymReject.within (by decide) (by decide) NoRelatedSymReject.taken record.noRelatedSymReject)
     (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
      (paired_none pairing))))

structure Quote where
  quoteReqID : Terminated 1  -- tag 131
  quoteID : Terminated 1  -- tag 117
  symbol : Terminated 1  -- tag 55
  securitySubType : Option (Terminated 1)  -- tag 762
  account : Option (Terminated 1)  -- tag 1
  bidPx : Option (Terminated 1)  -- tag 132
  bidYield : Option (Terminated 1)  -- tag 632
  offerPx : Option (Terminated 1)  -- tag 133
  offerYield : Option (Terminated 1)  -- tag 634
  bidSize : Option (Terminated 1)  -- tag 134
  offerSize : Option (Terminated 1)  -- tag 135
  validUntilTime : Option (Terminated 1)  -- tag 62
  settlDate : Option (Terminated 1)  -- tag 64
  noPartyIDs : List NoPartyIDs  -- tag 453

def Quote.parts (record : Quote) : List Part :=
  [Part.required [49, 51, 49] record.quoteReqID,
   Part.required [49, 49, 55] record.quoteID,
   Part.required [53, 53] record.symbol,
   Part.optional [55, 54, 50] record.securitySubType,
   Part.optional [49] record.account,
   Part.optional [49, 51, 50] record.bidPx,
   Part.optional [54, 51, 50] record.bidYield,
   Part.optional [49, 51, 51] record.offerPx,
   Part.optional [54, 51, 52] record.offerYield,
   Part.optional [49, 51, 52] record.bidSize,
   Part.optional [49, 51, 53] record.offerSize,
   Part.optional [54, 50] record.validUntilTime,
   Part.optional [54, 52] record.settlDate,
   Part.group [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within record.noPartyIDs]

def Quote.tags : List (List (List UInt8)) :=
  [[[49, 51, 49]], [[49, 49, 55]], [[53, 53]], [[55, 54, 50]], [[49]], [[49, 51, 50]], [[54, 51, 50]], [[49, 51, 51]], [[54, 51, 52]], [[49, 51, 52]], [[49, 51, 53]], [[54, 50]], [[54, 52]], [52, 53, 51] :: NoPartyIDs.members]

theorem Quote.shape (record : Quote) : record.parts.map Part.tags = Quote.tags := rfl

def Quote.decode (tokens : List Token) : Option Quote := do
  let quoteReqID ← readRequired [49, 51, 49] tokens
  let quoteID ← readRequired [49, 49, 55] tokens
  let symbol ← readRequired [53, 53] tokens
  let securitySubType ← readOptional [55, 54, 50] tokens
  let account ← readOptional [49] tokens
  let bidPx ← readOptional [49, 51, 50] tokens
  let bidYield ← readOptional [54, 51, 50] tokens
  let offerPx ← readOptional [49, 51, 51] tokens
  let offerYield ← readOptional [54, 51, 52] tokens
  let bidSize ← readOptional [49, 51, 52] tokens
  let offerSize ← readOptional [49, 51, 53] tokens
  let validUntilTime ← readOptional [54, 50] tokens
  let settlDate ← readOptional [54, 52] tokens
  let noPartyIDs ← readGroup [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.decode tokens
  pure { quoteReqID, quoteID, symbol, securitySubType, account, bidPx, bidYield, offerPx, offerYield, bidSize, offerSize, validUntilTime, settlDate, noPartyIDs }

theorem Quote.decode_agrees (record : Quote) (tokens : List Token)
    (agrees : ∀ tags ∈ Quote.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Quote.decode tokens = some record := by
  have distinct : Quote.tags.flatten.Nodup := by decide +kernel
  have quoteReqID := readRequired_part [49, 51, 49] record.quoteReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have quoteID := readRequired_part [49, 49, 55] record.quoteID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have securitySubType := readOptional_part [55, 54, 50] record.securitySubType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have bidPx := readOptional_part [49, 51, 50] record.bidPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have bidYield := readOptional_part [54, 51, 50] record.bidYield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have offerPx := readOptional_part [49, 51, 51] record.offerPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have offerYield := readOptional_part [54, 51, 52] record.offerYield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have bidSize := readOptional_part [49, 51, 52] record.bidSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have offerSize := readOptional_part [49, 51, 53] record.offerSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have validUntilTime := readOptional_part [54, 50] record.validUntilTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have settlDate := readOptional_part [54, 52] record.settlDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have noPartyIDs := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within NoPartyIDs.decode NoPartyIDs.decode_encode NoPartyIDs.led record.noPartyIDs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  simp only [Quote.decode, quoteReqID, quoteID, symbol, securitySubType, account, bidPx, bidYield, offerPx, offerYield, bidSize, offerSize, validUntilTime, settlDate, noPartyIDs, some_bind] <;> rfl

theorem Quote.taken (record : Quote) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 51, 49] record.quoteReqID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49, 55] record.quoteID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [55, 54, 50] record.securitySubType (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [49, 51, 50] record.bidPx (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [54, 51, 50] record.bidYield (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [49, 51, 51] record.offerPx (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [54, 51, 52] record.offerYield (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [49, 51, 52] record.bidSize (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49, 51, 53] record.offerSize (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [54, 50] record.validUntilTime (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [54, 52] record.settlDate (by decide) (by decide))
               (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within (by decide) (by decide) NoPartyIDs.taken record.noPartyIDs)
                (paired_none pairing))))))))))))))

structure QuoteStatusReport where
  quoteID : Terminated 1  -- tag 117
  quoteCancelType : Option (Terminated 1)  -- tag 298
  secondaryQuoteID : Terminated 1  -- tag 1751
  symbol : Terminated 1  -- tag 55
  securitySubType : Option (Terminated 1)  -- tag 762
  side : Option (Terminated 1)  -- tag 54
  account : Option (Terminated 1)  -- tag 1
  orderQty : Option (Terminated 1)  -- tag 38
  bidPx : Option (Terminated 1)  -- tag 132
  bidYield : Option (Terminated 1)  -- tag 632
  offerPx : Option (Terminated 1)  -- tag 133
  offerYield : Option (Terminated 1)  -- tag 634
  bidSize : Option (Terminated 1)  -- tag 134
  offerSize : Option (Terminated 1)  -- tag 135
  validUntilTime : Option (Terminated 1)  -- tag 62
  quoteStatus : Option (Terminated 1)  -- tag 297
  quoteRejectReason : Option (Terminated 1)  -- tag 300
  text : Option (Terminated 1)  -- tag 58
  noPartyIDs : List NoPartyIDs  -- tag 453

def QuoteStatusReport.parts (record : QuoteStatusReport) : List Part :=
  [Part.required [49, 49, 55] record.quoteID,
   Part.optional [50, 57, 56] record.quoteCancelType,
   Part.required [49, 55, 53, 49] record.secondaryQuoteID,
   Part.required [53, 53] record.symbol,
   Part.optional [55, 54, 50] record.securitySubType,
   Part.optional [53, 52] record.side,
   Part.optional [49] record.account,
   Part.optional [51, 56] record.orderQty,
   Part.optional [49, 51, 50] record.bidPx,
   Part.optional [54, 51, 50] record.bidYield,
   Part.optional [49, 51, 51] record.offerPx,
   Part.optional [54, 51, 52] record.offerYield,
   Part.optional [49, 51, 52] record.bidSize,
   Part.optional [49, 51, 53] record.offerSize,
   Part.optional [54, 50] record.validUntilTime,
   Part.optional [50, 57, 55] record.quoteStatus,
   Part.optional [51, 48, 48] record.quoteRejectReason,
   Part.optional [53, 56] record.text,
   Part.group [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within record.noPartyIDs]

def QuoteStatusReport.tags : List (List (List UInt8)) :=
  [[[49, 49, 55]], [[50, 57, 56]], [[49, 55, 53, 49]], [[53, 53]], [[55, 54, 50]], [[53, 52]], [[49]], [[51, 56]], [[49, 51, 50]], [[54, 51, 50]], [[49, 51, 51]], [[54, 51, 52]], [[49, 51, 52]], [[49, 51, 53]], [[54, 50]], [[50, 57, 55]], [[51, 48, 48]], [[53, 56]], [52, 53, 51] :: NoPartyIDs.members]

theorem QuoteStatusReport.shape (record : QuoteStatusReport) : record.parts.map Part.tags = QuoteStatusReport.tags := rfl

def QuoteStatusReport.decode (tokens : List Token) : Option QuoteStatusReport := do
  let quoteID ← readRequired [49, 49, 55] tokens
  let quoteCancelType ← readOptional [50, 57, 56] tokens
  let secondaryQuoteID ← readRequired [49, 55, 53, 49] tokens
  let symbol ← readRequired [53, 53] tokens
  let securitySubType ← readOptional [55, 54, 50] tokens
  let side ← readOptional [53, 52] tokens
  let account ← readOptional [49] tokens
  let orderQty ← readOptional [51, 56] tokens
  let bidPx ← readOptional [49, 51, 50] tokens
  let bidYield ← readOptional [54, 51, 50] tokens
  let offerPx ← readOptional [49, 51, 51] tokens
  let offerYield ← readOptional [54, 51, 52] tokens
  let bidSize ← readOptional [49, 51, 52] tokens
  let offerSize ← readOptional [49, 51, 53] tokens
  let validUntilTime ← readOptional [54, 50] tokens
  let quoteStatus ← readOptional [50, 57, 55] tokens
  let quoteRejectReason ← readOptional [51, 48, 48] tokens
  let text ← readOptional [53, 56] tokens
  let noPartyIDs ← readGroup [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.decode tokens
  pure { quoteID, quoteCancelType, secondaryQuoteID, symbol, securitySubType, side, account, orderQty, bidPx, bidYield, offerPx, offerYield, bidSize, offerSize, validUntilTime, quoteStatus, quoteRejectReason, text, noPartyIDs }

theorem QuoteStatusReport.decode_agrees (record : QuoteStatusReport) (tokens : List Token)
    (agrees : ∀ tags ∈ QuoteStatusReport.tags, select tags tokens = select tags (encodeParts record.parts)) :
    QuoteStatusReport.decode tokens = some record := by
  have distinct : QuoteStatusReport.tags.flatten.Nodup := by decide +kernel
  have quoteID := readRequired_part [49, 49, 55] record.quoteID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have quoteCancelType := readOptional_part [50, 57, 56] record.quoteCancelType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have secondaryQuoteID := readRequired_part [49, 55, 53, 49] record.secondaryQuoteID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have securitySubType := readOptional_part [55, 54, 50] record.securitySubType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have side := readOptional_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have orderQty := readOptional_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have bidPx := readOptional_part [49, 51, 50] record.bidPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have bidYield := readOptional_part [54, 51, 50] record.bidYield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have offerPx := readOptional_part [49, 51, 51] record.offerPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have offerYield := readOptional_part [54, 51, 52] record.offerYield tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have bidSize := readOptional_part [49, 51, 52] record.bidSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have offerSize := readOptional_part [49, 51, 53] record.offerSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have validUntilTime := readOptional_part [54, 50] record.validUntilTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have quoteStatus := readOptional_part [50, 57, 55] record.quoteStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have quoteRejectReason := readOptional_part [51, 48, 48] record.quoteRejectReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have noPartyIDs := readGroup_part [52, 53, 51] [52, 52, 56] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within NoPartyIDs.decode NoPartyIDs.decode_encode NoPartyIDs.led record.noPartyIDs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  simp only [QuoteStatusReport.decode, quoteID, quoteCancelType, secondaryQuoteID, symbol, securitySubType, side, account, orderQty, bidPx, bidYield, offerPx, offerYield, bidSize, offerSize, validUntilTime, quoteStatus, quoteRejectReason, text, noPartyIDs, some_bind] <;> rfl

theorem QuoteStatusReport.taken (record : QuoteStatusReport) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 49, 55] record.quoteID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [50, 57, 56] record.quoteCancelType (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [49, 55, 53, 49] record.secondaryQuoteID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [55, 54, 50] record.securitySubType (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [53, 52] record.side (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [51, 56] record.orderQty (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [49, 51, 50] record.bidPx (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [54, 51, 50] record.bidYield (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49, 51, 51] record.offerPx (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [54, 51, 52] record.offerYield (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [49, 51, 52] record.bidSize (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [49, 51, 53] record.offerSize (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [54, 50] record.validUntilTime (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [50, 57, 55] record.quoteStatus (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [51, 48, 48] record.quoteRejectReason (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_group pairing [52, 53, 51] NoPartyIDs.members NoPartyIDs.encode NoPartyIDs.within (by decide) (by decide) NoPartyIDs.taken record.noPartyIDs)
                     (paired_none pairing)))))))))))))))))))

structure TradingSessionStatus where
  tradSesReqID : Option (Terminated 1)  -- tag 335
  marketID : Option (Terminated 1)  -- tag 1301
  marketSegmentID : Option (Terminated 1)  -- tag 1300
  tradingSessionID : Terminated 1  -- tag 336
  tradingSessionSubID : Option (Terminated 1)  -- tag 625
  tradSesStatus : Terminated 1  -- tag 340
  tradSesEvent : Option (Terminated 1)  -- tag 1368
  tradSesStartTime : Option (Terminated 1)  -- tag 341
  tradSesStatusRejReason : Option (Terminated 1)  -- tag 567
  text : Option (Terminated 1)  -- tag 58
  symbol : Option (Terminated 1)  -- tag 55

def TradingSessionStatus.parts (record : TradingSessionStatus) : List Part :=
  [Part.optional [51, 51, 53] record.tradSesReqID,
   Part.optional [49, 51, 48, 49] record.marketID,
   Part.optional [49, 51, 48, 48] record.marketSegmentID,
   Part.required [51, 51, 54] record.tradingSessionID,
   Part.optional [54, 50, 53] record.tradingSessionSubID,
   Part.required [51, 52, 48] record.tradSesStatus,
   Part.optional [49, 51, 54, 56] record.tradSesEvent,
   Part.optional [51, 52, 49] record.tradSesStartTime,
   Part.optional [53, 54, 55] record.tradSesStatusRejReason,
   Part.optional [53, 56] record.text,
   Part.optional [53, 53] record.symbol]

def TradingSessionStatus.tags : List (List (List UInt8)) :=
  [[[51, 51, 53]], [[49, 51, 48, 49]], [[49, 51, 48, 48]], [[51, 51, 54]], [[54, 50, 53]], [[51, 52, 48]], [[49, 51, 54, 56]], [[51, 52, 49]], [[53, 54, 55]], [[53, 56]], [[53, 53]]]

theorem TradingSessionStatus.shape (record : TradingSessionStatus) : record.parts.map Part.tags = TradingSessionStatus.tags := rfl

def TradingSessionStatus.decode (tokens : List Token) : Option TradingSessionStatus := do
  let tradSesReqID ← readOptional [51, 51, 53] tokens
  let marketID ← readOptional [49, 51, 48, 49] tokens
  let marketSegmentID ← readOptional [49, 51, 48, 48] tokens
  let tradingSessionID ← readRequired [51, 51, 54] tokens
  let tradingSessionSubID ← readOptional [54, 50, 53] tokens
  let tradSesStatus ← readRequired [51, 52, 48] tokens
  let tradSesEvent ← readOptional [49, 51, 54, 56] tokens
  let tradSesStartTime ← readOptional [51, 52, 49] tokens
  let tradSesStatusRejReason ← readOptional [53, 54, 55] tokens
  let text ← readOptional [53, 56] tokens
  let symbol ← readOptional [53, 53] tokens
  pure { tradSesReqID, marketID, marketSegmentID, tradingSessionID, tradingSessionSubID, tradSesStatus, tradSesEvent, tradSesStartTime, tradSesStatusRejReason, text, symbol }

theorem TradingSessionStatus.decode_agrees (record : TradingSessionStatus) (tokens : List Token)
    (agrees : ∀ tags ∈ TradingSessionStatus.tags, select tags tokens = select tags (encodeParts record.parts)) :
    TradingSessionStatus.decode tokens = some record := by
  have distinct : TradingSessionStatus.tags.flatten.Nodup := by decide +kernel
  have tradSesReqID := readOptional_part [51, 51, 53] record.tradSesReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have marketID := readOptional_part [49, 51, 48, 49] record.marketID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have marketSegmentID := readOptional_part [49, 51, 48, 48] record.marketSegmentID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have tradingSessionID := readRequired_part [51, 51, 54] record.tradingSessionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have tradingSessionSubID := readOptional_part [54, 50, 53] record.tradingSessionSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have tradSesStatus := readRequired_part [51, 52, 48] record.tradSesStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have tradSesEvent := readOptional_part [49, 51, 54, 56] record.tradSesEvent tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have tradSesStartTime := readOptional_part [51, 52, 49] record.tradSesStartTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have tradSesStatusRejReason := readOptional_part [53, 54, 55] record.tradSesStatusRejReason tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have symbol := readOptional_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  simp only [TradingSessionStatus.decode, tradSesReqID, marketID, marketSegmentID, tradingSessionID, tradingSessionSubID, tradSesStatus, tradSesEvent, tradSesStartTime, tradSesStatusRejReason, text, symbol, some_bind] <;> rfl

theorem TradingSessionStatus.taken (record : TradingSessionStatus) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [51, 51, 53] record.tradSesReqID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49, 51, 48, 49] record.marketID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49, 51, 48, 48] record.marketSegmentID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [51, 51, 54] record.tradingSessionID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [54, 50, 53] record.tradingSessionSubID (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [51, 52, 48] record.tradSesStatus (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [49, 51, 54, 56] record.tradSesEvent (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [51, 52, 49] record.tradSesStartTime (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [53, 54, 55] record.tradSesStatusRejReason (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [53, 53] record.symbol (by decide) (by decide))
             (paired_none pairing)))))))))))

structure NoMarketSegments where
  marketID : Terminated 1  -- tag 1301
  marketSegmentID : Option (Terminated 1)  -- tag 1300

def NoMarketSegments.parts (record : NoMarketSegments) : List Part :=
  [Part.required [49, 51, 48, 49] record.marketID,
   Part.optional [49, 51, 48, 48] record.marketSegmentID]

def NoMarketSegments.tags : List (List (List UInt8)) :=
  [[[49, 51, 48, 49]], [[49, 51, 48, 48]]]

theorem NoMarketSegments.shape (record : NoMarketSegments) : record.parts.map Part.tags = NoMarketSegments.tags := rfl

def NoMarketSegments.decode (tokens : List Token) : Option NoMarketSegments := do
  let marketID ← readRequired [49, 51, 48, 49] tokens
  let marketSegmentID ← readOptional [49, 51, 48, 48] tokens
  pure { marketID, marketSegmentID }

theorem NoMarketSegments.decode_agrees (record : NoMarketSegments) (tokens : List Token)
    (agrees : ∀ tags ∈ NoMarketSegments.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoMarketSegments.decode tokens = some record := by
  have distinct : NoMarketSegments.tags.flatten.Nodup := by decide +kernel
  have marketID := readRequired_part [49, 51, 48, 49] record.marketID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have marketSegmentID := readOptional_part [49, 51, 48, 48] record.marketSegmentID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [NoMarketSegments.decode, marketID, marketSegmentID, some_bind] <;> rfl

theorem NoMarketSegments.taken (record : NoMarketSegments) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 51, 48, 49] record.marketID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49, 51, 48, 48] record.marketSegmentID (by decide) (by decide))
    (paired_none pairing))

def NoMarketSegments.members : List (List UInt8) := NoMarketSegments.tags.flatten

def NoMarketSegments.encode (entry : NoMarketSegments) : List Token := encodeParts entry.parts

theorem NoMarketSegments.decode_encode (entry : NoMarketSegments) : NoMarketSegments.decode entry.encode = some entry :=
  NoMarketSegments.decode_agrees entry _ (fun _ _ => rfl)

theorem NoMarketSegments.within (entry : NoMarketSegments) : ∀ token ∈ entry.encode, token.tag ∈ NoMarketSegments.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoMarketSegments.shape] at this

theorem NoMarketSegments.led (entry : NoMarketSegments) : Lead [49, 51, 48, 49] entry.encode :=
  lead_parts [49, 51, 48, 49] entry.marketID _ NoMarketSegments.tags.tail rfl (by decide +kernel)

structure NoUnderlyings where
  underlyingSecurityID : Terminated 1  -- tag 309
  underlyingSecurityIDSource : Option (Terminated 1)  -- tag 305

def NoUnderlyings.parts (record : NoUnderlyings) : List Part :=
  [Part.required [51, 48, 57] record.underlyingSecurityID,
   Part.optional [51, 48, 53] record.underlyingSecurityIDSource]

def NoUnderlyings.tags : List (List (List UInt8)) :=
  [[[51, 48, 57]], [[51, 48, 53]]]

theorem NoUnderlyings.shape (record : NoUnderlyings) : record.parts.map Part.tags = NoUnderlyings.tags := rfl

def NoUnderlyings.decode (tokens : List Token) : Option NoUnderlyings := do
  let underlyingSecurityID ← readRequired [51, 48, 57] tokens
  let underlyingSecurityIDSource ← readOptional [51, 48, 53] tokens
  pure { underlyingSecurityID, underlyingSecurityIDSource }

theorem NoUnderlyings.decode_agrees (record : NoUnderlyings) (tokens : List Token)
    (agrees : ∀ tags ∈ NoUnderlyings.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoUnderlyings.decode tokens = some record := by
  have distinct : NoUnderlyings.tags.flatten.Nodup := by decide +kernel
  have underlyingSecurityID := readRequired_part [51, 48, 57] record.underlyingSecurityID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have underlyingSecurityIDSource := readOptional_part [51, 48, 53] record.underlyingSecurityIDSource tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [NoUnderlyings.decode, underlyingSecurityID, underlyingSecurityIDSource, some_bind] <;> rfl

theorem NoUnderlyings.taken (record : NoUnderlyings) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [51, 48, 57] record.underlyingSecurityID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [51, 48, 53] record.underlyingSecurityIDSource (by decide) (by decide))
    (paired_none pairing))

def NoUnderlyings.members : List (List UInt8) := NoUnderlyings.tags.flatten

def NoUnderlyings.encode (entry : NoUnderlyings) : List Token := encodeParts entry.parts

theorem NoUnderlyings.decode_encode (entry : NoUnderlyings) : NoUnderlyings.decode entry.encode = some entry :=
  NoUnderlyings.decode_agrees entry _ (fun _ _ => rfl)

theorem NoUnderlyings.within (entry : NoUnderlyings) : ∀ token ∈ entry.encode, token.tag ∈ NoUnderlyings.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoUnderlyings.shape] at this

theorem NoUnderlyings.led (entry : NoUnderlyings) : Lead [51, 48, 57] entry.encode :=
  lead_parts [51, 48, 57] entry.underlyingSecurityID _ NoUnderlyings.tags.tail rfl (by decide +kernel)

structure SecurityDefinition where
  securityReqID : Terminated 1  -- tag 320
  securityResponseID : Terminated 1  -- tag 322
  securityResponseType : Terminated 1  -- tag 323
  symbol : Terminated 1  -- tag 55
  securityDesc : Option (Terminated 1)  -- tag 107
  noMarketSegments : List NoMarketSegments  -- tag 1310
  maturityDate : Option (Terminated 1)  -- tag 541
  contractMultiplier : Option (Terminated 1)  -- tag 231
  strikePrice : Option (Terminated 1)  -- tag 202
  putOrCall : Option (Terminated 1)  -- tag 201
  noUnderlyings : List NoUnderlyings  -- tag 711

def SecurityDefinition.parts (record : SecurityDefinition) : List Part :=
  [Part.required [51, 50, 48] record.securityReqID,
   Part.required [51, 50, 50] record.securityResponseID,
   Part.required [51, 50, 51] record.securityResponseType,
   Part.required [53, 53] record.symbol,
   Part.optional [49, 48, 55] record.securityDesc,
   Part.group [49, 51, 49, 48] NoMarketSegments.members NoMarketSegments.encode NoMarketSegments.within record.noMarketSegments,
   Part.optional [53, 52, 49] record.maturityDate,
   Part.optional [50, 51, 49] record.contractMultiplier,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.group [55, 49, 49] NoUnderlyings.members NoUnderlyings.encode NoUnderlyings.within record.noUnderlyings]

def SecurityDefinition.tags : List (List (List UInt8)) :=
  [[[51, 50, 48]], [[51, 50, 50]], [[51, 50, 51]], [[53, 53]], [[49, 48, 55]], [49, 51, 49, 48] :: NoMarketSegments.members, [[53, 52, 49]], [[50, 51, 49]], [[50, 48, 50]], [[50, 48, 49]], [55, 49, 49] :: NoUnderlyings.members]

theorem SecurityDefinition.shape (record : SecurityDefinition) : record.parts.map Part.tags = SecurityDefinition.tags := rfl

def SecurityDefinition.decode (tokens : List Token) : Option SecurityDefinition := do
  let securityReqID ← readRequired [51, 50, 48] tokens
  let securityResponseID ← readRequired [51, 50, 50] tokens
  let securityResponseType ← readRequired [51, 50, 51] tokens
  let symbol ← readRequired [53, 53] tokens
  let securityDesc ← readOptional [49, 48, 55] tokens
  let noMarketSegments ← readGroup [49, 51, 49, 48] [49, 51, 48, 49] NoMarketSegments.members NoMarketSegments.decode tokens
  let maturityDate ← readOptional [53, 52, 49] tokens
  let contractMultiplier ← readOptional [50, 51, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let noUnderlyings ← readGroup [55, 49, 49] [51, 48, 57] NoUnderlyings.members NoUnderlyings.decode tokens
  pure { securityReqID, securityResponseID, securityResponseType, symbol, securityDesc, noMarketSegments, maturityDate, contractMultiplier, strikePrice, putOrCall, noUnderlyings }

theorem SecurityDefinition.decode_agrees (record : SecurityDefinition) (tokens : List Token)
    (agrees : ∀ tags ∈ SecurityDefinition.tags, select tags tokens = select tags (encodeParts record.parts)) :
    SecurityDefinition.decode tokens = some record := by
  have distinct : SecurityDefinition.tags.flatten.Nodup := by decide +kernel
  have securityReqID := readRequired_part [51, 50, 48] record.securityReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have securityResponseID := readRequired_part [51, 50, 50] record.securityResponseID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have securityResponseType := readRequired_part [51, 50, 51] record.securityResponseType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have securityDesc := readOptional_part [49, 48, 55] record.securityDesc tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have noMarketSegments := readGroup_part [49, 51, 49, 48] [49, 51, 48, 49] NoMarketSegments.members NoMarketSegments.encode NoMarketSegments.within NoMarketSegments.decode NoMarketSegments.decode_encode NoMarketSegments.led record.noMarketSegments tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have maturityDate := readOptional_part [53, 52, 49] record.maturityDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have contractMultiplier := readOptional_part [50, 51, 49] record.contractMultiplier tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have noUnderlyings := readGroup_part [55, 49, 49] [51, 48, 57] NoUnderlyings.members NoUnderlyings.encode NoUnderlyings.within NoUnderlyings.decode NoUnderlyings.decode_encode NoUnderlyings.led record.noUnderlyings tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  simp only [SecurityDefinition.decode, securityReqID, securityResponseID, securityResponseType, symbol, securityDesc, noMarketSegments, maturityDate, contractMultiplier, strikePrice, putOrCall, noUnderlyings, some_bind] <;> rfl

theorem SecurityDefinition.taken (record : SecurityDefinition) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [51, 50, 48] record.securityReqID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [51, 50, 50] record.securityResponseID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [51, 50, 51] record.securityResponseType (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [49, 48, 55] record.securityDesc (by decide) (by decide))
       (paired_cons pairing _ _ (paired_group pairing [49, 51, 49, 48] NoMarketSegments.members NoMarketSegments.encode NoMarketSegments.within (by decide) (by decide) NoMarketSegments.taken record.noMarketSegments)
        (paired_cons pairing _ _ (paired_optional pairing [53, 52, 49] record.maturityDate (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [50, 51, 49] record.contractMultiplier (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
            (paired_cons pairing _ _ (paired_group pairing [55, 49, 49] NoUnderlyings.members NoUnderlyings.encode NoUnderlyings.within (by decide) (by decide) NoUnderlyings.taken record.noUnderlyings)
             (paired_none pairing)))))))))))

structure SecurityStatus where
  securityStatusReqID : Option (Terminated 1)  -- tag 324
  symbol : Option (Terminated 1)  -- tag 55
  transactTime : Option (Terminated 1)  -- tag 60
  securityTradingStatus : Terminated 1  -- tag 326
  marketID : Option (Terminated 1)  -- tag 1301
  marketSegmentID : Option (Terminated 1)  -- tag 1300
  text : Option (Terminated 1)  -- tag 58

def SecurityStatus.parts (record : SecurityStatus) : List Part :=
  [Part.optional [51, 50, 52] record.securityStatusReqID,
   Part.optional [53, 53] record.symbol,
   Part.optional [54, 48] record.transactTime,
   Part.required [51, 50, 54] record.securityTradingStatus,
   Part.optional [49, 51, 48, 49] record.marketID,
   Part.optional [49, 51, 48, 48] record.marketSegmentID,
   Part.optional [53, 56] record.text]

def SecurityStatus.tags : List (List (List UInt8)) :=
  [[[51, 50, 52]], [[53, 53]], [[54, 48]], [[51, 50, 54]], [[49, 51, 48, 49]], [[49, 51, 48, 48]], [[53, 56]]]

theorem SecurityStatus.shape (record : SecurityStatus) : record.parts.map Part.tags = SecurityStatus.tags := rfl

def SecurityStatus.decode (tokens : List Token) : Option SecurityStatus := do
  let securityStatusReqID ← readOptional [51, 50, 52] tokens
  let symbol ← readOptional [53, 53] tokens
  let transactTime ← readOptional [54, 48] tokens
  let securityTradingStatus ← readRequired [51, 50, 54] tokens
  let marketID ← readOptional [49, 51, 48, 49] tokens
  let marketSegmentID ← readOptional [49, 51, 48, 48] tokens
  let text ← readOptional [53, 56] tokens
  pure { securityStatusReqID, symbol, transactTime, securityTradingStatus, marketID, marketSegmentID, text }

theorem SecurityStatus.decode_agrees (record : SecurityStatus) (tokens : List Token)
    (agrees : ∀ tags ∈ SecurityStatus.tags, select tags tokens = select tags (encodeParts record.parts)) :
    SecurityStatus.decode tokens = some record := by
  have distinct : SecurityStatus.tags.flatten.Nodup := by decide +kernel
  have securityStatusReqID := readOptional_part [51, 50, 52] record.securityStatusReqID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have symbol := readOptional_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have transactTime := readOptional_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have securityTradingStatus := readRequired_part [51, 50, 54] record.securityTradingStatus tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have marketID := readOptional_part [49, 51, 48, 49] record.marketID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have marketSegmentID := readOptional_part [49, 51, 48, 48] record.marketSegmentID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  simp only [SecurityStatus.decode, securityStatusReqID, symbol, transactTime, securityTradingStatus, marketID, marketSegmentID, text, some_bind] <;> rfl

theorem SecurityStatus.taken (record : SecurityStatus) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [51, 50, 52] record.securityStatusReqID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [53, 53] record.symbol (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [54, 48] record.transactTime (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [51, 50, 54] record.securityTradingStatus (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [49, 51, 48, 49] record.marketID (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [49, 51, 48, 48] record.marketSegmentID (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
         (paired_none pairing)))))))

structure NoRelatedSymNews where
  symbol : Terminated 1  -- tag 55

def NoRelatedSymNews.parts (record : NoRelatedSymNews) : List Part :=
  [Part.required [53, 53] record.symbol]

def NoRelatedSymNews.tags : List (List (List UInt8)) :=
  [[[53, 53]]]

theorem NoRelatedSymNews.shape (record : NoRelatedSymNews) : record.parts.map Part.tags = NoRelatedSymNews.tags := rfl

def NoRelatedSymNews.decode (tokens : List Token) : Option NoRelatedSymNews := do
  let symbol ← readRequired [53, 53] tokens
  pure { symbol }

theorem NoRelatedSymNews.decode_agrees (record : NoRelatedSymNews) (tokens : List Token)
    (agrees : ∀ tags ∈ NoRelatedSymNews.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoRelatedSymNews.decode tokens = some record := by
  have distinct : NoRelatedSymNews.tags.flatten.Nodup := by decide +kernel
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  simp only [NoRelatedSymNews.decode, symbol, some_bind] <;> rfl

theorem NoRelatedSymNews.taken (record : NoRelatedSymNews) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
   (paired_none pairing)

def NoRelatedSymNews.members : List (List UInt8) := NoRelatedSymNews.tags.flatten

def NoRelatedSymNews.encode (entry : NoRelatedSymNews) : List Token := encodeParts entry.parts

theorem NoRelatedSymNews.decode_encode (entry : NoRelatedSymNews) : NoRelatedSymNews.decode entry.encode = some entry :=
  NoRelatedSymNews.decode_agrees entry _ (fun _ _ => rfl)

theorem NoRelatedSymNews.within (entry : NoRelatedSymNews) : ∀ token ∈ entry.encode, token.tag ∈ NoRelatedSymNews.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoRelatedSymNews.shape] at this

theorem NoRelatedSymNews.led (entry : NoRelatedSymNews) : Lead [53, 53] entry.encode :=
  lead_parts [53, 53] entry.symbol _ NoRelatedSymNews.tags.tail rfl (by decide +kernel)

structure NoLinesOfText where
  text : Terminated 1  -- tag 58
  encodedText : Option (List UInt8)  -- tag 355

def NoLinesOfText.parts (record : NoLinesOfText) : List Part :=
  [Part.required [53, 56] record.text,
   Part.dataOptional [51, 53, 52] [51, 53, 53] record.encodedText]

def NoLinesOfText.tags : List (List (List UInt8)) :=
  [[[53, 56]], [[51, 53, 52], [51, 53, 53]]]

theorem NoLinesOfText.shape (record : NoLinesOfText) : record.parts.map Part.tags = NoLinesOfText.tags := rfl

def NoLinesOfText.decode (tokens : List Token) : Option NoLinesOfText := do
  let text ← readRequired [53, 56] tokens
  let encodedText ← readDataOptional [51, 53, 52] [51, 53, 53] tokens
  pure { text, encodedText }

theorem NoLinesOfText.decode_agrees (record : NoLinesOfText) (tokens : List Token)
    (agrees : ∀ tags ∈ NoLinesOfText.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoLinesOfText.decode tokens = some record := by
  have distinct : NoLinesOfText.tags.flatten.Nodup := by decide +kernel
  have text := readRequired_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have encodedText := readDataOptional_part [51, 53, 52] [51, 53, 53] record.encodedText tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [NoLinesOfText.decode, text, encodedText, some_bind] <;> rfl

theorem NoLinesOfText.taken (record : NoLinesOfText) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 56] record.text (by decide) (by decide))
   (paired_cons pairing _ _ (paired_dataOptional pairing [51, 53, 52] [51, 53, 53] record.encodedText (by decide) (by decide))
    (paired_none pairing))

def NoLinesOfText.members : List (List UInt8) := NoLinesOfText.tags.flatten

def NoLinesOfText.encode (entry : NoLinesOfText) : List Token := encodeParts entry.parts

theorem NoLinesOfText.decode_encode (entry : NoLinesOfText) : NoLinesOfText.decode entry.encode = some entry :=
  NoLinesOfText.decode_agrees entry _ (fun _ _ => rfl)

theorem NoLinesOfText.within (entry : NoLinesOfText) : ∀ token ∈ entry.encode, token.tag ∈ NoLinesOfText.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoLinesOfText.shape] at this

theorem NoLinesOfText.led (entry : NoLinesOfText) : Lead [53, 56] entry.encode :=
  lead_parts [53, 56] entry.text _ NoLinesOfText.tags.tail rfl (by decide +kernel)

structure News where
  origTime : Option (Terminated 1)  -- tag 42
  urgency : Option (Terminated 1)  -- tag 61
  headline : Terminated 1  -- tag 148
  encodedHeadline : Option (List UInt8)  -- tag 359
  noRelatedSymNews : List NoRelatedSymNews  -- tag 146
  noLinesOfText : List NoLinesOfText  -- tag 33
  uRLLink : Option (Terminated 1)  -- tag 149

def News.parts (record : News) : List Part :=
  [Part.optional [52, 50] record.origTime,
   Part.optional [54, 49] record.urgency,
   Part.required [49, 52, 56] record.headline,
   Part.dataOptional [51, 53, 56] [51, 53, 57] record.encodedHeadline,
   Part.group [49, 52, 54] NoRelatedSymNews.members NoRelatedSymNews.encode NoRelatedSymNews.within record.noRelatedSymNews,
   Part.group [51, 51] NoLinesOfText.members NoLinesOfText.encode NoLinesOfText.within record.noLinesOfText,
   Part.optional [49, 52, 57] record.uRLLink]

def News.tags : List (List (List UInt8)) :=
  [[[52, 50]], [[54, 49]], [[49, 52, 56]], [[51, 53, 56], [51, 53, 57]], [49, 52, 54] :: NoRelatedSymNews.members, [51, 51] :: NoLinesOfText.members, [[49, 52, 57]]]

theorem News.shape (record : News) : record.parts.map Part.tags = News.tags := rfl

def News.decode (tokens : List Token) : Option News := do
  let origTime ← readOptional [52, 50] tokens
  let urgency ← readOptional [54, 49] tokens
  let headline ← readRequired [49, 52, 56] tokens
  let encodedHeadline ← readDataOptional [51, 53, 56] [51, 53, 57] tokens
  let noRelatedSymNews ← readGroup [49, 52, 54] [53, 53] NoRelatedSymNews.members NoRelatedSymNews.decode tokens
  let noLinesOfText ← readGroup [51, 51] [53, 56] NoLinesOfText.members NoLinesOfText.decode tokens
  let uRLLink ← readOptional [49, 52, 57] tokens
  pure { origTime, urgency, headline, encodedHeadline, noRelatedSymNews, noLinesOfText, uRLLink }

theorem News.decode_agrees (record : News) (tokens : List Token)
    (agrees : ∀ tags ∈ News.tags, select tags tokens = select tags (encodeParts record.parts)) :
    News.decode tokens = some record := by
  have distinct : News.tags.flatten.Nodup := by decide +kernel
  have origTime := readOptional_part [52, 50] record.origTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have urgency := readOptional_part [54, 49] record.urgency tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have headline := readRequired_part [49, 52, 56] record.headline tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have encodedHeadline := readDataOptional_part [51, 53, 56] [51, 53, 57] record.encodedHeadline tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have noRelatedSymNews := readGroup_part [49, 52, 54] [53, 53] NoRelatedSymNews.members NoRelatedSymNews.encode NoRelatedSymNews.within NoRelatedSymNews.decode NoRelatedSymNews.decode_encode NoRelatedSymNews.led record.noRelatedSymNews tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have noLinesOfText := readGroup_part [51, 51] [53, 56] NoLinesOfText.members NoLinesOfText.encode NoLinesOfText.within NoLinesOfText.decode NoLinesOfText.decode_encode NoLinesOfText.led record.noLinesOfText tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have uRLLink := readOptional_part [49, 52, 57] record.uRLLink tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  simp only [News.decode, origTime, urgency, headline, encodedHeadline, noRelatedSymNews, noLinesOfText, uRLLink, some_bind] <;> rfl

theorem News.taken (record : News) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [52, 50] record.origTime (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [54, 49] record.urgency (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [49, 52, 56] record.headline (by decide) (by decide))
     (paired_cons pairing _ _ (paired_dataOptional pairing [51, 53, 56] [51, 53, 57] record.encodedHeadline (by decide) (by decide))
      (paired_cons pairing _ _ (paired_group pairing [49, 52, 54] NoRelatedSymNews.members NoRelatedSymNews.encode NoRelatedSymNews.within (by decide) (by decide) NoRelatedSymNews.taken record.noRelatedSymNews)
       (paired_cons pairing _ _ (paired_group pairing [51, 51] NoLinesOfText.members NoLinesOfText.encode NoLinesOfText.within (by decide) (by decide) NoLinesOfText.taken record.noLinesOfText)
        (paired_cons pairing _ _ (paired_optional pairing [49, 52, 57] record.uRLLink (by decide) (by decide))
         (paired_none pairing)))))))

inductive Message where
  | logon (header : Header) (r0 : Logon)
  | logout (header : Header) (r0 : Logout)
  | reject (header : Header) (r0 : Reject)
  | resendRequest (header : Header) (r0 : ResendRequest)
  | sequenceReset (header : Header) (r0 : SequenceReset)
  | testRequest (header : Header) (r0 : TestRequest)
  | heartbeat (header : Header) (r0 : Heartbeat)
  | businessMessageReject (header : Header) (r0 : BusinessMessageReject)
  | executionReport (header : Header) (r0 : ExecutionReport)
  | orderCancelReject (header : Header) (r0 : OrderCancelReject)
  | tradeCaptureReport (header : Header) (r0 : TradeCaptureReport)
  | tradeCaptureReportAck (header : Header) (r0 : TradeCaptureReportAck)
  | massQuoteAcknowledgement (header : Header) (r0 : MassQuoteAcknowledgement)
  | quoteRequest (header : Header) (r0 : QuoteRequest)
  | quoteRequestReject (header : Header) (r0 : QuoteRequestReject)
  | quote (header : Header) (r0 : Quote)
  | quoteStatusReport (header : Header) (r0 : QuoteStatusReport)
  | tradingSessionStatus (header : Header) (r0 : TradingSessionStatus)
  | securityDefinition (header : Header) (r0 : SecurityDefinition)
  | securityStatus (header : Header) (r0 : SecurityStatus)
  | news (header : Header) (r0 : News)

def Message.tokens : Message → List Token
  | .logon header r0 => ⟨[51, 53], [65]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .logout header r0 => ⟨[51, 53], [53]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .reject header r0 => ⟨[51, 53], [51]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .resendRequest header r0 => ⟨[51, 53], [50]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .sequenceReset header r0 => ⟨[51, 53], [52]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .testRequest header r0 => ⟨[51, 53], [49]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .heartbeat header r0 => ⟨[51, 53], [48]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .businessMessageReject header r0 => ⟨[51, 53], [106]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .executionReport header r0 => ⟨[51, 53], [56]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .orderCancelReject header r0 => ⟨[51, 53], [57]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .tradeCaptureReport header r0 => ⟨[51, 53], [65, 69]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .tradeCaptureReportAck header r0 => ⟨[51, 53], [65, 82]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .massQuoteAcknowledgement header r0 => ⟨[51, 53], [98]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .quoteRequest header r0 => ⟨[51, 53], [82]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .quoteRequestReject header r0 => ⟨[51, 53], [65, 71]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .quote header r0 => ⟨[51, 53], [83]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .quoteStatusReport header r0 => ⟨[51, 53], [65, 73]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .tradingSessionStatus header r0 => ⟨[51, 53], [104]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .securityDefinition header r0 => ⟨[51, 53], [100]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .securityStatus header r0 => ⟨[51, 53], [102]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .news header r0 => ⟨[51, 53], [66]⟩ :: encodeParts (header.parts ++ r0.parts)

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
      else if token.value = [51] then
        if known (Header.tags ++ Reject.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Reject.decode rest
          pure (.reject header r0)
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
      else if token.value = [49] then
        if known (Header.tags ++ TestRequest.tags) rest then do
          let header ← Header.decode rest
          let r0 ← TestRequest.decode rest
          pure (.testRequest header r0)
        else none
      else if token.value = [48] then
        if known (Header.tags ++ Heartbeat.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Heartbeat.decode rest
          pure (.heartbeat header r0)
        else none
      else if token.value = [106] then
        if known (Header.tags ++ BusinessMessageReject.tags) rest then do
          let header ← Header.decode rest
          let r0 ← BusinessMessageReject.decode rest
          pure (.businessMessageReject header r0)
        else none
      else if token.value = [56] then
        if known (Header.tags ++ ExecutionReport.tags) rest then do
          let header ← Header.decode rest
          let r0 ← ExecutionReport.decode rest
          pure (.executionReport header r0)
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
      else if token.value = [65, 82] then
        if known (Header.tags ++ TradeCaptureReportAck.tags) rest then do
          let header ← Header.decode rest
          let r0 ← TradeCaptureReportAck.decode rest
          pure (.tradeCaptureReportAck header r0)
        else none
      else if token.value = [98] then
        if known (Header.tags ++ MassQuoteAcknowledgement.tags) rest then do
          let header ← Header.decode rest
          let r0 ← MassQuoteAcknowledgement.decode rest
          pure (.massQuoteAcknowledgement header r0)
        else none
      else if token.value = [82] then
        if known (Header.tags ++ QuoteRequest.tags) rest then do
          let header ← Header.decode rest
          let r0 ← QuoteRequest.decode rest
          pure (.quoteRequest header r0)
        else none
      else if token.value = [65, 71] then
        if known (Header.tags ++ QuoteRequestReject.tags) rest then do
          let header ← Header.decode rest
          let r0 ← QuoteRequestReject.decode rest
          pure (.quoteRequestReject header r0)
        else none
      else if token.value = [83] then
        if known (Header.tags ++ Quote.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Quote.decode rest
          pure (.quote header r0)
        else none
      else if token.value = [65, 73] then
        if known (Header.tags ++ QuoteStatusReport.tags) rest then do
          let header ← Header.decode rest
          let r0 ← QuoteStatusReport.decode rest
          pure (.quoteStatusReport header r0)
        else none
      else if token.value = [104] then
        if known (Header.tags ++ TradingSessionStatus.tags) rest then do
          let header ← Header.decode rest
          let r0 ← TradingSessionStatus.decode rest
          pure (.tradingSessionStatus header r0)
        else none
      else if token.value = [100] then
        if known (Header.tags ++ SecurityDefinition.tags) rest then do
          let header ← Header.decode rest
          let r0 ← SecurityDefinition.decode rest
          pure (.securityDefinition header r0)
        else none
      else if token.value = [102] then
        if known (Header.tags ++ SecurityStatus.tags) rest then do
          let header ← Header.decode rest
          let r0 ← SecurityStatus.decode rest
          pure (.securityStatus header r0)
        else none
      else if token.value = [66] then
        if known (Header.tags ++ News.tags) rest then do
          let header ← Header.decode rest
          let r0 ← News.decode rest
          pure (.news header r0)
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

theorem Message.decode_reject (header : Header) (r0 : Reject) :
    Message.decode (Message.tokens (.reject header r0)) = some (.reject header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Reject.tags) rfl rfl (by decide +kernel))
  have c1 := Reject.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Reject.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Reject.tags) rfl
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

theorem Message.decode_testRequest (header : Header) (r0 : TestRequest) :
    Message.decode (Message.tokens (.testRequest header r0)) = some (.testRequest header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (TestRequest.tags) rfl rfl (by decide +kernel))
  have c1 := TestRequest.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (TestRequest.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ TestRequest.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_heartbeat (header : Header) (r0 : Heartbeat) :
    Message.decode (Message.tokens (.heartbeat header r0)) = some (.heartbeat header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Heartbeat.tags) rfl rfl (by decide +kernel))
  have c1 := Heartbeat.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Heartbeat.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Heartbeat.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_businessMessageReject (header : Header) (r0 : BusinessMessageReject) :
    Message.decode (Message.tokens (.businessMessageReject header r0)) = some (.businessMessageReject header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (BusinessMessageReject.tags) rfl rfl (by decide +kernel))
  have c1 := BusinessMessageReject.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (BusinessMessageReject.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ BusinessMessageReject.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_executionReport (header : Header) (r0 : ExecutionReport) :
    Message.decode (Message.tokens (.executionReport header r0)) = some (.executionReport header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (ExecutionReport.tags) rfl rfl (by decide +kernel))
  have c1 := ExecutionReport.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (ExecutionReport.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ ExecutionReport.tags) rfl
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

theorem Message.decode_tradeCaptureReportAck (header : Header) (r0 : TradeCaptureReportAck) :
    Message.decode (Message.tokens (.tradeCaptureReportAck header r0)) = some (.tradeCaptureReportAck header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (TradeCaptureReportAck.tags) rfl rfl (by decide +kernel))
  have c1 := TradeCaptureReportAck.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (TradeCaptureReportAck.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ TradeCaptureReportAck.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_massQuoteAcknowledgement (header : Header) (r0 : MassQuoteAcknowledgement) :
    Message.decode (Message.tokens (.massQuoteAcknowledgement header r0)) = some (.massQuoteAcknowledgement header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (MassQuoteAcknowledgement.tags) rfl rfl (by decide +kernel))
  have c1 := MassQuoteAcknowledgement.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (MassQuoteAcknowledgement.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ MassQuoteAcknowledgement.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_quoteRequest (header : Header) (r0 : QuoteRequest) :
    Message.decode (Message.tokens (.quoteRequest header r0)) = some (.quoteRequest header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (QuoteRequest.tags) rfl rfl (by decide +kernel))
  have c1 := QuoteRequest.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (QuoteRequest.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ QuoteRequest.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_quoteRequestReject (header : Header) (r0 : QuoteRequestReject) :
    Message.decode (Message.tokens (.quoteRequestReject header r0)) = some (.quoteRequestReject header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (QuoteRequestReject.tags) rfl rfl (by decide +kernel))
  have c1 := QuoteRequestReject.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (QuoteRequestReject.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ QuoteRequestReject.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_quote (header : Header) (r0 : Quote) :
    Message.decode (Message.tokens (.quote header r0)) = some (.quote header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Quote.tags) rfl rfl (by decide +kernel))
  have c1 := Quote.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Quote.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Quote.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_quoteStatusReport (header : Header) (r0 : QuoteStatusReport) :
    Message.decode (Message.tokens (.quoteStatusReport header r0)) = some (.quoteStatusReport header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (QuoteStatusReport.tags) rfl rfl (by decide +kernel))
  have c1 := QuoteStatusReport.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (QuoteStatusReport.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ QuoteStatusReport.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_tradingSessionStatus (header : Header) (r0 : TradingSessionStatus) :
    Message.decode (Message.tokens (.tradingSessionStatus header r0)) = some (.tradingSessionStatus header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (TradingSessionStatus.tags) rfl rfl (by decide +kernel))
  have c1 := TradingSessionStatus.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (TradingSessionStatus.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ TradingSessionStatus.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_securityDefinition (header : Header) (r0 : SecurityDefinition) :
    Message.decode (Message.tokens (.securityDefinition header r0)) = some (.securityDefinition header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (SecurityDefinition.tags) rfl rfl (by decide +kernel))
  have c1 := SecurityDefinition.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (SecurityDefinition.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ SecurityDefinition.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_securityStatus (header : Header) (r0 : SecurityStatus) :
    Message.decode (Message.tokens (.securityStatus header r0)) = some (.securityStatus header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (SecurityStatus.tags) rfl rfl (by decide +kernel))
  have c1 := SecurityStatus.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (SecurityStatus.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ SecurityStatus.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_news (header : Header) (r0 : News) :
    Message.decode (Message.tokens (.news header r0)) = some (.news header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (News.tags) rfl rfl (by decide +kernel))
  have c1 := News.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (News.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ News.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_tokens (message : Message) : Message.decode message.tokens = some message := by
  cases message with
  | logon header r0 => exact Message.decode_logon header r0
  | logout header r0 => exact Message.decode_logout header r0
  | reject header r0 => exact Message.decode_reject header r0
  | resendRequest header r0 => exact Message.decode_resendRequest header r0
  | sequenceReset header r0 => exact Message.decode_sequenceReset header r0
  | testRequest header r0 => exact Message.decode_testRequest header r0
  | heartbeat header r0 => exact Message.decode_heartbeat header r0
  | businessMessageReject header r0 => exact Message.decode_businessMessageReject header r0
  | executionReport header r0 => exact Message.decode_executionReport header r0
  | orderCancelReject header r0 => exact Message.decode_orderCancelReject header r0
  | tradeCaptureReport header r0 => exact Message.decode_tradeCaptureReport header r0
  | tradeCaptureReportAck header r0 => exact Message.decode_tradeCaptureReportAck header r0
  | massQuoteAcknowledgement header r0 => exact Message.decode_massQuoteAcknowledgement header r0
  | quoteRequest header r0 => exact Message.decode_quoteRequest header r0
  | quoteRequestReject header r0 => exact Message.decode_quoteRequestReject header r0
  | quote header r0 => exact Message.decode_quote header r0
  | quoteStatusReport header r0 => exact Message.decode_quoteStatusReport header r0
  | tradingSessionStatus header r0 => exact Message.decode_tradingSessionStatus header r0
  | securityDefinition header r0 => exact Message.decode_securityDefinition header r0
  | securityStatus header r0 => exact Message.decode_securityStatus header r0
  | news header r0 => exact Message.decode_news header r0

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

theorem Message.decodeBytes_reject (header : Header) (r0 : Reject) :
    Message.decodeBytes (Message.encode (.reject header r0)) = some (.reject header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [51]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Reject.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_reject header r0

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

theorem Message.decodeBytes_testRequest (header : Header) (r0 : TestRequest) :
    Message.decodeBytes (Message.encode (.testRequest header r0)) = some (.testRequest header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [49]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (TestRequest.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_testRequest header r0

theorem Message.decodeBytes_heartbeat (header : Header) (r0 : Heartbeat) :
    Message.decodeBytes (Message.encode (.heartbeat header r0)) = some (.heartbeat header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [48]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Heartbeat.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_heartbeat header r0

theorem Message.decodeBytes_businessMessageReject (header : Header) (r0 : BusinessMessageReject) :
    Message.decodeBytes (Message.encode (.businessMessageReject header r0)) = some (.businessMessageReject header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [106]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (BusinessMessageReject.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_businessMessageReject header r0

theorem Message.decodeBytes_executionReport (header : Header) (r0 : ExecutionReport) :
    Message.decodeBytes (Message.encode (.executionReport header r0)) = some (.executionReport header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [56]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (ExecutionReport.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_executionReport header r0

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

theorem Message.decodeBytes_tradeCaptureReportAck (header : Header) (r0 : TradeCaptureReportAck) :
    Message.decodeBytes (Message.encode (.tradeCaptureReportAck header r0)) = some (.tradeCaptureReportAck header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65, 82]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (TradeCaptureReportAck.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_tradeCaptureReportAck header r0

theorem Message.decodeBytes_massQuoteAcknowledgement (header : Header) (r0 : MassQuoteAcknowledgement) :
    Message.decodeBytes (Message.encode (.massQuoteAcknowledgement header r0)) = some (.massQuoteAcknowledgement header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [98]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (MassQuoteAcknowledgement.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_massQuoteAcknowledgement header r0

theorem Message.decodeBytes_quoteRequest (header : Header) (r0 : QuoteRequest) :
    Message.decodeBytes (Message.encode (.quoteRequest header r0)) = some (.quoteRequest header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [82]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (QuoteRequest.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_quoteRequest header r0

theorem Message.decodeBytes_quoteRequestReject (header : Header) (r0 : QuoteRequestReject) :
    Message.decodeBytes (Message.encode (.quoteRequestReject header r0)) = some (.quoteRequestReject header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65, 71]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (QuoteRequestReject.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_quoteRequestReject header r0

theorem Message.decodeBytes_quote (header : Header) (r0 : Quote) :
    Message.decodeBytes (Message.encode (.quote header r0)) = some (.quote header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [83]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Quote.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_quote header r0

theorem Message.decodeBytes_quoteStatusReport (header : Header) (r0 : QuoteStatusReport) :
    Message.decodeBytes (Message.encode (.quoteStatusReport header r0)) = some (.quoteStatusReport header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65, 73]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (QuoteStatusReport.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_quoteStatusReport header r0

theorem Message.decodeBytes_tradingSessionStatus (header : Header) (r0 : TradingSessionStatus) :
    Message.decodeBytes (Message.encode (.tradingSessionStatus header r0)) = some (.tradingSessionStatus header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [104]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (TradingSessionStatus.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_tradingSessionStatus header r0

theorem Message.decodeBytes_securityDefinition (header : Header) (r0 : SecurityDefinition) :
    Message.decodeBytes (Message.encode (.securityDefinition header r0)) = some (.securityDefinition header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [100]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (SecurityDefinition.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_securityDefinition header r0

theorem Message.decodeBytes_securityStatus (header : Header) (r0 : SecurityStatus) :
    Message.decodeBytes (Message.encode (.securityStatus header r0)) = some (.securityStatus header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [102]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (SecurityStatus.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_securityStatus header r0

theorem Message.decodeBytes_news (header : Header) (r0 : News) :
    Message.decodeBytes (Message.encode (.news header r0)) = some (.news header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [66]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (News.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_news header r0

theorem Message.decodeBytes_encode (message : Message) : Message.decodeBytes message.encode = some message := by
  cases message with
  | logon header r0 => exact Message.decodeBytes_logon header r0
  | logout header r0 => exact Message.decodeBytes_logout header r0
  | reject header r0 => exact Message.decodeBytes_reject header r0
  | resendRequest header r0 => exact Message.decodeBytes_resendRequest header r0
  | sequenceReset header r0 => exact Message.decodeBytes_sequenceReset header r0
  | testRequest header r0 => exact Message.decodeBytes_testRequest header r0
  | heartbeat header r0 => exact Message.decodeBytes_heartbeat header r0
  | businessMessageReject header r0 => exact Message.decodeBytes_businessMessageReject header r0
  | executionReport header r0 => exact Message.decodeBytes_executionReport header r0
  | orderCancelReject header r0 => exact Message.decodeBytes_orderCancelReject header r0
  | tradeCaptureReport header r0 => exact Message.decodeBytes_tradeCaptureReport header r0
  | tradeCaptureReportAck header r0 => exact Message.decodeBytes_tradeCaptureReportAck header r0
  | massQuoteAcknowledgement header r0 => exact Message.decodeBytes_massQuoteAcknowledgement header r0
  | quoteRequest header r0 => exact Message.decodeBytes_quoteRequest header r0
  | quoteRequestReject header r0 => exact Message.decodeBytes_quoteRequestReject header r0
  | quote header r0 => exact Message.decodeBytes_quote header r0
  | quoteStatusReport header r0 => exact Message.decodeBytes_quoteStatusReport header r0
  | tradingSessionStatus header r0 => exact Message.decodeBytes_tradingSessionStatus header r0
  | securityDefinition header r0 => exact Message.decodeBytes_securityDefinition header r0
  | securityStatus header r0 => exact Message.decodeBytes_securityStatus header r0
  | news header r0 => exact Message.decodeBytes_news header r0

/-- BeginString as the venue fixes it: FIX.4.4 -/
def begin : List UInt8 := [56, 61, 70, 73, 88, 46, 52, 46, 52, 1]

def Packet.encode (message : Message) : List UInt8 := encodeFix begin Message.encode message

def Packet.decode (bytes : List UInt8) : Option (Message × List UInt8) := decodeFix begin Message.decodeBytes bytes

theorem Packet.decode_encode (message : Message) (rest : List UInt8) :
    Packet.decode (Packet.encode message ++ rest) = some (message, rest) :=
  decodeFix_encodeFix begin Message.encode Message.decodeBytes Message.decodeBytes_encode message rest

end Omi.TadawulSaudiexchangeGeniumFixV126Exchange
