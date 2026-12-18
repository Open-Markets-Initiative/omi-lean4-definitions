import Wire

/-!
# Chicago Board Options Exchange Order Entry v2.8.25, Client messages

Generated from the Fix model, with the proofs its structure calls for: every message decodes back to
what was encoded; MsgType, and each field a message's arms are chosen by, selects the message it names;
BodyLength is written from the body and CheckSum from every byte before it.

Fields are read by tag wherever they stand, as Fix allows, and written in the order the model lists
them. A repeating group keeps its order: its count, then each entry led by its delimiter. A message
carrying a tag its model does not list is not read. Values are kept as their text, byte for byte.

License: MIT No Attribution
-/

namespace Omi.CboeC1optionsOrderentryFixV2825Client

/-- No field of this tree is data, so every value ends at the separator -/
def pairing : Pairing := []

structure Header where
  senderCompID : Terminated 1  -- tag 49
  senderSubID : Terminated 1  -- tag 50
  targetCompID : Terminated 1  -- tag 56
  targetSubID : Terminated 1  -- tag 57
  msgSeqNum : Terminated 1  -- tag 34
  possDupFlag : Option (Terminated 1)  -- tag 43
  sendingTime : Terminated 1  -- tag 52
  origSendingTime : Option (Terminated 1)  -- tag 122
  onBehalfOfCompId : Option (Terminated 1)  -- tag 115
  onBehalfOfSubID : Option (Terminated 1)  -- tag 116
  deliverToCompId : Option (Terminated 1)  -- tag 128
  deliverToSubID : Option (Terminated 1)  -- tag 129
  senderLocationID : Option (Terminated 1)  -- tag 142

def Header.parts (record : Header) : List Part :=
  [Part.required [52, 57] record.senderCompID,
   Part.required [53, 48] record.senderSubID,
   Part.required [53, 54] record.targetCompID,
   Part.required [53, 55] record.targetSubID,
   Part.required [51, 52] record.msgSeqNum,
   Part.optional [52, 51] record.possDupFlag,
   Part.required [53, 50] record.sendingTime,
   Part.optional [49, 50, 50] record.origSendingTime,
   Part.optional [49, 49, 53] record.onBehalfOfCompId,
   Part.optional [49, 49, 54] record.onBehalfOfSubID,
   Part.optional [49, 50, 56] record.deliverToCompId,
   Part.optional [49, 50, 57] record.deliverToSubID,
   Part.optional [49, 52, 50] record.senderLocationID]

def Header.tags : List (List (List UInt8)) :=
  [[[52, 57]], [[53, 48]], [[53, 54]], [[53, 55]], [[51, 52]], [[52, 51]], [[53, 50]], [[49, 50, 50]], [[49, 49, 53]], [[49, 49, 54]], [[49, 50, 56]], [[49, 50, 57]], [[49, 52, 50]]]

theorem Header.shape (record : Header) : record.parts.map Part.tags = Header.tags := rfl

def Header.decode (tokens : List Token) : Option Header := do
  let senderCompID ← readRequired [52, 57] tokens
  let senderSubID ← readRequired [53, 48] tokens
  let targetCompID ← readRequired [53, 54] tokens
  let targetSubID ← readRequired [53, 55] tokens
  let msgSeqNum ← readRequired [51, 52] tokens
  let possDupFlag ← readOptional [52, 51] tokens
  let sendingTime ← readRequired [53, 50] tokens
  let origSendingTime ← readOptional [49, 50, 50] tokens
  let onBehalfOfCompId ← readOptional [49, 49, 53] tokens
  let onBehalfOfSubID ← readOptional [49, 49, 54] tokens
  let deliverToCompId ← readOptional [49, 50, 56] tokens
  let deliverToSubID ← readOptional [49, 50, 57] tokens
  let senderLocationID ← readOptional [49, 52, 50] tokens
  pure { senderCompID, senderSubID, targetCompID, targetSubID, msgSeqNum, possDupFlag, sendingTime, origSendingTime, onBehalfOfCompId, onBehalfOfSubID, deliverToCompId, deliverToSubID, senderLocationID }

theorem Header.decode_agrees (record : Header) (tokens : List Token)
    (agrees : ∀ tags ∈ Header.tags, select tags tokens = select tags (encodeParts record.parts)) :
    Header.decode tokens = some record := by
  have distinct : Header.tags.flatten.Nodup := by decide +kernel
  have senderCompID := readRequired_part [52, 57] record.senderCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have senderSubID := readRequired_part [53, 48] record.senderSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have targetCompID := readRequired_part [53, 54] record.targetCompID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have targetSubID := readRequired_part [53, 55] record.targetSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have msgSeqNum := readRequired_part [51, 52] record.msgSeqNum tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have possDupFlag := readOptional_part [52, 51] record.possDupFlag tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have sendingTime := readRequired_part [53, 50] record.sendingTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have origSendingTime := readOptional_part [49, 50, 50] record.origSendingTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have onBehalfOfCompId := readOptional_part [49, 49, 53] record.onBehalfOfCompId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have onBehalfOfSubID := readOptional_part [49, 49, 54] record.onBehalfOfSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have deliverToCompId := readOptional_part [49, 50, 56] record.deliverToCompId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have deliverToSubID := readOptional_part [49, 50, 57] record.deliverToSubID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have senderLocationID := readOptional_part [49, 52, 50] record.senderLocationID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  simp only [Header.decode, senderCompID, senderSubID, targetCompID, targetSubID, msgSeqNum, possDupFlag, sendingTime, origSendingTime, onBehalfOfCompId, onBehalfOfSubID, deliverToCompId, deliverToSubID, senderLocationID, some_bind] <;> rfl

theorem Header.taken (record : Header) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [52, 57] record.senderCompID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [53, 48] record.senderSubID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 54] record.targetCompID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 55] record.targetSubID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [51, 52] record.msgSeqNum (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [52, 51] record.possDupFlag (by decide) (by decide))
        (paired_cons pairing _ _ (paired_required pairing [53, 50] record.sendingTime (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [49, 50, 50] record.origSendingTime (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [49, 49, 53] record.onBehalfOfCompId (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [49, 49, 54] record.onBehalfOfSubID (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49, 50, 56] record.deliverToCompId (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [49, 50, 57] record.deliverToSubID (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [49, 52, 50] record.senderLocationID (by decide) (by decide))
               (paired_none pairing)))))))))))))

structure LogonandCarriedOrderRestatement where
  heartbeatInterval : Terminated 1  -- tag 108

def LogonandCarriedOrderRestatement.parts (record : LogonandCarriedOrderRestatement) : List Part :=
  [Part.required [49, 48, 56] record.heartbeatInterval]

def LogonandCarriedOrderRestatement.tags : List (List (List UInt8)) :=
  [[[49, 48, 56]]]

theorem LogonandCarriedOrderRestatement.shape (record : LogonandCarriedOrderRestatement) : record.parts.map Part.tags = LogonandCarriedOrderRestatement.tags := rfl

def LogonandCarriedOrderRestatement.decode (tokens : List Token) : Option LogonandCarriedOrderRestatement := do
  let heartbeatInterval ← readRequired [49, 48, 56] tokens
  pure { heartbeatInterval }

theorem LogonandCarriedOrderRestatement.decode_agrees (record : LogonandCarriedOrderRestatement) (tokens : List Token)
    (agrees : ∀ tags ∈ LogonandCarriedOrderRestatement.tags, select tags tokens = select tags (encodeParts record.parts)) :
    LogonandCarriedOrderRestatement.decode tokens = some record := by
  have distinct : LogonandCarriedOrderRestatement.tags.flatten.Nodup := by decide +kernel
  have heartbeatInterval := readRequired_part [49, 48, 56] record.heartbeatInterval tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  simp only [LogonandCarriedOrderRestatement.decode, heartbeatInterval, some_bind] <;> rfl

theorem LogonandCarriedOrderRestatement.taken (record : LogonandCarriedOrderRestatement) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 48, 56] record.heartbeatInterval (by decide) (by decide))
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

structure SequenceReset where
  newSeqNo : Terminated 1  -- tag 36
  gapFillFlag : Option (Terminated 1)  -- tag 123

def SequenceReset.parts (record : SequenceReset) : List Part :=
  [Part.required [51, 54] record.newSeqNo,
   Part.optional [49, 50, 51] record.gapFillFlag]

def SequenceReset.tags : List (List (List UInt8)) :=
  [[[51, 54]], [[49, 50, 51]]]

theorem SequenceReset.shape (record : SequenceReset) : record.parts.map Part.tags = SequenceReset.tags := rfl

def SequenceReset.decode (tokens : List Token) : Option SequenceReset := do
  let newSeqNo ← readRequired [51, 54] tokens
  let gapFillFlag ← readOptional [49, 50, 51] tokens
  pure { newSeqNo, gapFillFlag }

theorem SequenceReset.decode_agrees (record : SequenceReset) (tokens : List Token)
    (agrees : ∀ tags ∈ SequenceReset.tags, select tags tokens = select tags (encodeParts record.parts)) :
    SequenceReset.decode tokens = some record := by
  have distinct : SequenceReset.tags.flatten.Nodup := by decide +kernel
  have newSeqNo := readRequired_part [51, 54] record.newSeqNo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have gapFillFlag := readOptional_part [49, 50, 51] record.gapFillFlag tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  simp only [SequenceReset.decode, newSeqNo, gapFillFlag, some_bind] <;> rfl

theorem SequenceReset.taken (record : SequenceReset) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [51, 54] record.newSeqNo (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49, 50, 51] record.gapFillFlag (by decide) (by decide))
    (paired_none pairing))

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

structure NewOrderSingle where
  possResend : Option (Terminated 1)  -- tag 97
  account : Option (Terminated 1)  -- tag 1
  clOrdId : Terminated 1  -- tag 11
  transactTime : Terminated 1  -- tag 60
  openClose : Terminated 1  -- tag 77
  securityType : Terminated 1  -- tag 167
  maturityMonth : Option (Terminated 1)  -- tag 200
  maturityDay : Option (Terminated 1)  -- tag 205
  putOrCall : Option (Terminated 1)  -- tag 201
  strikePrice : Option (Terminated 1)  -- tag 202
  symbol : Terminated 1  -- tag 55
  side : Terminated 1  -- tag 54
  orderQty : Terminated 1  -- tag 38
  maxFloor : Option (Terminated 1)  -- tag 111
  displayRange : Option (Terminated 1)  -- tag 8020
  ordType : Terminated 1  -- tag 40
  price : Option (Terminated 1)  -- tag 44
  stopPx : Option (Terminated 1)  -- tag 99
  minQty : Option (Terminated 1)  -- tag 110
  rule80A : Option (Terminated 1)  -- tag 47
  timeInForce : Option (Terminated 1)  -- tag 59
  sessionEligibility : Option (Terminated 1)  -- tag 22017
  expireTime : Option (Terminated 1)  -- tag 126
  execInst : Option (Terminated 1)  -- tag 18
  riskReset : Option (Terminated 1)  -- tag 7692
  preventMatch : Option (Terminated 1)  -- tag 7928
  routingInst : Option (Terminated 1)  -- tag 9303
  routDeliveryMethod : Option (Terminated 1)  -- tag 9350
  routStrategy : Option (Terminated 1)  -- tag 9400
  exDestination : Option (Terminated 1)  -- tag 100
  displayIndicator : Option (Terminated 1)  -- tag 9479
  clearingFirm : Option (Terminated 1)  -- tag 439
  clearingAccount : Option (Terminated 1)  -- tag 440
  attributedQuote : Option (Terminated 1)  -- tag 9732
  clientID : Option (Terminated 1)  -- tag 109
  clearingOptionalData : Option (Terminated 1)  -- tag 9324
  targetPartyID : Option (Terminated 1)  -- tag 1462
  auctionID : Option (Terminated 1)  -- tag 9370
  routingFirmID : Option (Terminated 1)  -- tag 7933
  customGroupID : Option (Terminated 1)  -- tag 7699
  frequentTraderID : Option (Terminated 1)  -- tag 21097
  oRS : Option (Terminated 1)  -- tag 22003
  compression : Option (Terminated 1)  -- tag 22006
  floorRoutingInst : Option (Terminated 1)  -- tag 22303
  floorDestination : Option (Terminated 1)  -- tag 22100
  priceType : Option (Terminated 1)  -- tag 423
  orderOrigin : Option (Terminated 1)  -- tag 9465
  held : Option (Terminated 1)  -- tag 20012
  fLEXAuctionDuration : Option (Terminated 1)  -- tag 21010
  fLEXHedgeExecInst : Option (Terminated 1)  -- tag 21005
  fLEXPreFacilPrice : Option (Terminated 1)  -- tag 21008
  terminalOperatorId : Option (Terminated 1)  -- tag 22021
  additionalClientInfo : Option (Terminated 1)  -- tag 22022
  delta : Option (Terminated 1)  -- tag 22023
  referencePrice : Option (Terminated 1)  -- tag 22025

def NewOrderSingle.parts (record : NewOrderSingle) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.optional [49] record.account,
   Part.required [49, 49] record.clOrdId,
   Part.required [54, 48] record.transactTime,
   Part.required [55, 55] record.openClose,
   Part.required [49, 54, 55] record.securityType,
   Part.optional [50, 48, 48] record.maturityMonth,
   Part.optional [50, 48, 53] record.maturityDay,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.required [53, 53] record.symbol,
   Part.required [53, 52] record.side,
   Part.required [51, 56] record.orderQty,
   Part.optional [49, 49, 49] record.maxFloor,
   Part.optional [56, 48, 50, 48] record.displayRange,
   Part.required [52, 48] record.ordType,
   Part.optional [52, 52] record.price,
   Part.optional [57, 57] record.stopPx,
   Part.optional [49, 49, 48] record.minQty,
   Part.optional [52, 55] record.rule80A,
   Part.optional [53, 57] record.timeInForce,
   Part.optional [50, 50, 48, 49, 55] record.sessionEligibility,
   Part.optional [49, 50, 54] record.expireTime,
   Part.optional [49, 56] record.execInst,
   Part.optional [55, 54, 57, 50] record.riskReset,
   Part.optional [55, 57, 50, 56] record.preventMatch,
   Part.optional [57, 51, 48, 51] record.routingInst,
   Part.optional [57, 51, 53, 48] record.routDeliveryMethod,
   Part.optional [57, 52, 48, 48] record.routStrategy,
   Part.optional [49, 48, 48] record.exDestination,
   Part.optional [57, 52, 55, 57] record.displayIndicator,
   Part.optional [52, 51, 57] record.clearingFirm,
   Part.optional [52, 52, 48] record.clearingAccount,
   Part.optional [57, 55, 51, 50] record.attributedQuote,
   Part.optional [49, 48, 57] record.clientID,
   Part.optional [57, 51, 50, 52] record.clearingOptionalData,
   Part.optional [49, 52, 54, 50] record.targetPartyID,
   Part.optional [57, 51, 55, 48] record.auctionID,
   Part.optional [55, 57, 51, 51] record.routingFirmID,
   Part.optional [55, 54, 57, 57] record.customGroupID,
   Part.optional [50, 49, 48, 57, 55] record.frequentTraderID,
   Part.optional [50, 50, 48, 48, 51] record.oRS,
   Part.optional [50, 50, 48, 48, 54] record.compression,
   Part.optional [50, 50, 51, 48, 51] record.floorRoutingInst,
   Part.optional [50, 50, 49, 48, 48] record.floorDestination,
   Part.optional [52, 50, 51] record.priceType,
   Part.optional [57, 52, 54, 53] record.orderOrigin,
   Part.optional [50, 48, 48, 49, 50] record.held,
   Part.optional [50, 49, 48, 49, 48] record.fLEXAuctionDuration,
   Part.optional [50, 49, 48, 48, 53] record.fLEXHedgeExecInst,
   Part.optional [50, 49, 48, 48, 56] record.fLEXPreFacilPrice,
   Part.optional [50, 50, 48, 50, 49] record.terminalOperatorId,
   Part.optional [50, 50, 48, 50, 50] record.additionalClientInfo,
   Part.optional [50, 50, 48, 50, 51] record.delta,
   Part.optional [50, 50, 48, 50, 53] record.referencePrice]

def NewOrderSingle.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[49]], [[49, 49]], [[54, 48]], [[55, 55]], [[49, 54, 55]], [[50, 48, 48]], [[50, 48, 53]], [[50, 48, 49]], [[50, 48, 50]], [[53, 53]], [[53, 52]], [[51, 56]], [[49, 49, 49]], [[56, 48, 50, 48]], [[52, 48]], [[52, 52]], [[57, 57]], [[49, 49, 48]], [[52, 55]], [[53, 57]], [[50, 50, 48, 49, 55]], [[49, 50, 54]], [[49, 56]], [[55, 54, 57, 50]], [[55, 57, 50, 56]], [[57, 51, 48, 51]], [[57, 51, 53, 48]], [[57, 52, 48, 48]], [[49, 48, 48]], [[57, 52, 55, 57]], [[52, 51, 57]], [[52, 52, 48]], [[57, 55, 51, 50]], [[49, 48, 57]], [[57, 51, 50, 52]], [[49, 52, 54, 50]], [[57, 51, 55, 48]], [[55, 57, 51, 51]], [[55, 54, 57, 57]], [[50, 49, 48, 57, 55]], [[50, 50, 48, 48, 51]], [[50, 50, 48, 48, 54]], [[50, 50, 51, 48, 51]], [[50, 50, 49, 48, 48]], [[52, 50, 51]], [[57, 52, 54, 53]], [[50, 48, 48, 49, 50]], [[50, 49, 48, 49, 48]], [[50, 49, 48, 48, 53]], [[50, 49, 48, 48, 56]], [[50, 50, 48, 50, 49]], [[50, 50, 48, 50, 50]], [[50, 50, 48, 50, 51]], [[50, 50, 48, 50, 53]]]

theorem NewOrderSingle.shape (record : NewOrderSingle) : record.parts.map Part.tags = NewOrderSingle.tags := rfl

def NewOrderSingle.decode (tokens : List Token) : Option NewOrderSingle := do
  let possResend ← readOptional [57, 55] tokens
  let account ← readOptional [49] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let transactTime ← readRequired [54, 48] tokens
  let openClose ← readRequired [55, 55] tokens
  let securityType ← readRequired [49, 54, 55] tokens
  let maturityMonth ← readOptional [50, 48, 48] tokens
  let maturityDay ← readOptional [50, 48, 53] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let symbol ← readRequired [53, 53] tokens
  let side ← readRequired [53, 52] tokens
  let orderQty ← readRequired [51, 56] tokens
  let maxFloor ← readOptional [49, 49, 49] tokens
  let displayRange ← readOptional [56, 48, 50, 48] tokens
  let ordType ← readRequired [52, 48] tokens
  let price ← readOptional [52, 52] tokens
  let stopPx ← readOptional [57, 57] tokens
  let minQty ← readOptional [49, 49, 48] tokens
  let rule80A ← readOptional [52, 55] tokens
  let timeInForce ← readOptional [53, 57] tokens
  let sessionEligibility ← readOptional [50, 50, 48, 49, 55] tokens
  let expireTime ← readOptional [49, 50, 54] tokens
  let execInst ← readOptional [49, 56] tokens
  let riskReset ← readOptional [55, 54, 57, 50] tokens
  let preventMatch ← readOptional [55, 57, 50, 56] tokens
  let routingInst ← readOptional [57, 51, 48, 51] tokens
  let routDeliveryMethod ← readOptional [57, 51, 53, 48] tokens
  let routStrategy ← readOptional [57, 52, 48, 48] tokens
  let exDestination ← readOptional [49, 48, 48] tokens
  let displayIndicator ← readOptional [57, 52, 55, 57] tokens
  let clearingFirm ← readOptional [52, 51, 57] tokens
  let clearingAccount ← readOptional [52, 52, 48] tokens
  let attributedQuote ← readOptional [57, 55, 51, 50] tokens
  let clientID ← readOptional [49, 48, 57] tokens
  let clearingOptionalData ← readOptional [57, 51, 50, 52] tokens
  let targetPartyID ← readOptional [49, 52, 54, 50] tokens
  let auctionID ← readOptional [57, 51, 55, 48] tokens
  let routingFirmID ← readOptional [55, 57, 51, 51] tokens
  let customGroupID ← readOptional [55, 54, 57, 57] tokens
  let frequentTraderID ← readOptional [50, 49, 48, 57, 55] tokens
  let oRS ← readOptional [50, 50, 48, 48, 51] tokens
  let compression ← readOptional [50, 50, 48, 48, 54] tokens
  let floorRoutingInst ← readOptional [50, 50, 51, 48, 51] tokens
  let floorDestination ← readOptional [50, 50, 49, 48, 48] tokens
  let priceType ← readOptional [52, 50, 51] tokens
  let orderOrigin ← readOptional [57, 52, 54, 53] tokens
  let held ← readOptional [50, 48, 48, 49, 50] tokens
  let fLEXAuctionDuration ← readOptional [50, 49, 48, 49, 48] tokens
  let fLEXHedgeExecInst ← readOptional [50, 49, 48, 48, 53] tokens
  let fLEXPreFacilPrice ← readOptional [50, 49, 48, 48, 56] tokens
  let terminalOperatorId ← readOptional [50, 50, 48, 50, 49] tokens
  let additionalClientInfo ← readOptional [50, 50, 48, 50, 50] tokens
  let delta ← readOptional [50, 50, 48, 50, 51] tokens
  let referencePrice ← readOptional [50, 50, 48, 50, 53] tokens
  pure { possResend, account, clOrdId, transactTime, openClose, securityType, maturityMonth, maturityDay, putOrCall, strikePrice, symbol, side, orderQty, maxFloor, displayRange, ordType, price, stopPx, minQty, rule80A, timeInForce, sessionEligibility, expireTime, execInst, riskReset, preventMatch, routingInst, routDeliveryMethod, routStrategy, exDestination, displayIndicator, clearingFirm, clearingAccount, attributedQuote, clientID, clearingOptionalData, targetPartyID, auctionID, routingFirmID, customGroupID, frequentTraderID, oRS, compression, floorRoutingInst, floorDestination, priceType, orderOrigin, held, fLEXAuctionDuration, fLEXHedgeExecInst, fLEXPreFacilPrice, terminalOperatorId, additionalClientInfo, delta, referencePrice }

theorem NewOrderSingle.decode_agrees (record : NewOrderSingle) (tokens : List Token)
    (agrees : ∀ tags ∈ NewOrderSingle.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NewOrderSingle.decode tokens = some record := by
  have distinct : NewOrderSingle.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have openClose := readRequired_part [55, 55] record.openClose tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have securityType := readRequired_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have maturityMonth := readOptional_part [50, 48, 48] record.maturityMonth tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have maturityDay := readOptional_part [50, 48, 53] record.maturityDay tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have orderQty := readRequired_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have maxFloor := readOptional_part [49, 49, 49] record.maxFloor tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have displayRange := readOptional_part [56, 48, 50, 48] record.displayRange tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have ordType := readRequired_part [52, 48] record.ordType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have price := readOptional_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have stopPx := readOptional_part [57, 57] record.stopPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have minQty := readOptional_part [49, 49, 48] record.minQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have rule80A := readOptional_part [52, 55] record.rule80A tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have timeInForce := readOptional_part [53, 57] record.timeInForce tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have sessionEligibility := readOptional_part [50, 50, 48, 49, 55] record.sessionEligibility tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have expireTime := readOptional_part [49, 50, 54] record.expireTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  have execInst := readOptional_part [49, 56] record.execInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 23 (by decide +kernel)))
  have riskReset := readOptional_part [55, 54, 57, 50] record.riskReset tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 24 (by decide +kernel)))
  have preventMatch := readOptional_part [55, 57, 50, 56] record.preventMatch tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 25 (by decide +kernel)))
  have routingInst := readOptional_part [57, 51, 48, 51] record.routingInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 26 (by decide +kernel)))
  have routDeliveryMethod := readOptional_part [57, 51, 53, 48] record.routDeliveryMethod tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 27 (by decide +kernel)))
  have routStrategy := readOptional_part [57, 52, 48, 48] record.routStrategy tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 28 (by decide +kernel)))
  have exDestination := readOptional_part [49, 48, 48] record.exDestination tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 29 (by decide +kernel)))
  have displayIndicator := readOptional_part [57, 52, 55, 57] record.displayIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 30 (by decide +kernel)))
  have clearingFirm := readOptional_part [52, 51, 57] record.clearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 31 (by decide +kernel)))
  have clearingAccount := readOptional_part [52, 52, 48] record.clearingAccount tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 32 (by decide +kernel)))
  have attributedQuote := readOptional_part [57, 55, 51, 50] record.attributedQuote tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 33 (by decide +kernel)))
  have clientID := readOptional_part [49, 48, 57] record.clientID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 34 (by decide +kernel)))
  have clearingOptionalData := readOptional_part [57, 51, 50, 52] record.clearingOptionalData tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 35 (by decide +kernel)))
  have targetPartyID := readOptional_part [49, 52, 54, 50] record.targetPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 36 (by decide +kernel)))
  have auctionID := readOptional_part [57, 51, 55, 48] record.auctionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 37 (by decide +kernel)))
  have routingFirmID := readOptional_part [55, 57, 51, 51] record.routingFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 38 (by decide +kernel)))
  have customGroupID := readOptional_part [55, 54, 57, 57] record.customGroupID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 39 (by decide +kernel)))
  have frequentTraderID := readOptional_part [50, 49, 48, 57, 55] record.frequentTraderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 40 (by decide +kernel)))
  have oRS := readOptional_part [50, 50, 48, 48, 51] record.oRS tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 41 (by decide +kernel)))
  have compression := readOptional_part [50, 50, 48, 48, 54] record.compression tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 42 (by decide +kernel)))
  have floorRoutingInst := readOptional_part [50, 50, 51, 48, 51] record.floorRoutingInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 43 (by decide +kernel)))
  have floorDestination := readOptional_part [50, 50, 49, 48, 48] record.floorDestination tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 44 (by decide +kernel)))
  have priceType := readOptional_part [52, 50, 51] record.priceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 45 (by decide +kernel)))
  have orderOrigin := readOptional_part [57, 52, 54, 53] record.orderOrigin tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 46 (by decide +kernel)))
  have held := readOptional_part [50, 48, 48, 49, 50] record.held tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 47 (by decide +kernel)))
  have fLEXAuctionDuration := readOptional_part [50, 49, 48, 49, 48] record.fLEXAuctionDuration tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 48 (by decide +kernel)))
  have fLEXHedgeExecInst := readOptional_part [50, 49, 48, 48, 53] record.fLEXHedgeExecInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 49 (by decide +kernel)))
  have fLEXPreFacilPrice := readOptional_part [50, 49, 48, 48, 56] record.fLEXPreFacilPrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 50 (by decide +kernel)))
  have terminalOperatorId := readOptional_part [50, 50, 48, 50, 49] record.terminalOperatorId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 51 (by decide +kernel)))
  have additionalClientInfo := readOptional_part [50, 50, 48, 50, 50] record.additionalClientInfo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 52 (by decide +kernel)))
  have delta := readOptional_part [50, 50, 48, 50, 51] record.delta tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 53 (by decide +kernel)))
  have referencePrice := readOptional_part [50, 50, 48, 50, 53] record.referencePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 54 (by decide +kernel)))
  simp only [NewOrderSingle.decode, possResend, account, clOrdId, transactTime, openClose, securityType, maturityMonth, maturityDay, putOrCall, strikePrice, symbol, side, orderQty, maxFloor, displayRange, ordType, price, stopPx, minQty, rule80A, timeInForce, sessionEligibility, expireTime, execInst, riskReset, preventMatch, routingInst, routDeliveryMethod, routStrategy, exDestination, displayIndicator, clearingFirm, clearingAccount, attributedQuote, clientID, clearingOptionalData, targetPartyID, auctionID, routingFirmID, customGroupID, frequentTraderID, oRS, compression, floorRoutingInst, floorDestination, priceType, orderOrigin, held, fLEXAuctionDuration, fLEXHedgeExecInst, fLEXPreFacilPrice, terminalOperatorId, additionalClientInfo, delta, referencePrice, some_bind] <;> rfl

theorem NewOrderSingle.taken (record : NewOrderSingle) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [55, 55] record.openClose (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [49, 54, 55] record.securityType (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48] record.maturityMonth (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [50, 48, 53] record.maturityDay (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
            (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
             (paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
              (paired_cons pairing _ _ (paired_required pairing [51, 56] record.orderQty (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [49, 49, 49] record.maxFloor (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [56, 48, 50, 48] record.displayRange (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_required pairing [52, 48] record.ordType (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [52, 52] record.price (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [57, 57] record.stopPx (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [49, 49, 48] record.minQty (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [52, 55] record.rule80A (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [53, 57] record.timeInForce (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 55] record.sessionEligibility (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_optional pairing [49, 50, 54] record.expireTime (by decide) (by decide))
                         (paired_cons pairing _ _ (paired_optional pairing [49, 56] record.execInst (by decide) (by decide))
                          (paired_cons pairing _ _ (paired_optional pairing [55, 54, 57, 50] record.riskReset (by decide) (by decide))
                           (paired_cons pairing _ _ (paired_optional pairing [55, 57, 50, 56] record.preventMatch (by decide) (by decide))
                            (paired_cons pairing _ _ (paired_optional pairing [57, 51, 48, 51] record.routingInst (by decide) (by decide))
                             (paired_cons pairing _ _ (paired_optional pairing [57, 51, 53, 48] record.routDeliveryMethod (by decide) (by decide))
                              (paired_cons pairing _ _ (paired_optional pairing [57, 52, 48, 48] record.routStrategy (by decide) (by decide))
                               (paired_cons pairing _ _ (paired_optional pairing [49, 48, 48] record.exDestination (by decide) (by decide))
                                (paired_cons pairing _ _ (paired_optional pairing [57, 52, 55, 57] record.displayIndicator (by decide) (by decide))
                                 (paired_cons pairing _ _ (paired_optional pairing [52, 51, 57] record.clearingFirm (by decide) (by decide))
                                  (paired_cons pairing _ _ (paired_optional pairing [52, 52, 48] record.clearingAccount (by decide) (by decide))
                                   (paired_cons pairing _ _ (paired_optional pairing [57, 55, 51, 50] record.attributedQuote (by decide) (by decide))
                                    (paired_cons pairing _ _ (paired_optional pairing [49, 48, 57] record.clientID (by decide) (by decide))
                                     (paired_cons pairing _ _ (paired_optional pairing [57, 51, 50, 52] record.clearingOptionalData (by decide) (by decide))
                                      (paired_cons pairing _ _ (paired_optional pairing [49, 52, 54, 50] record.targetPartyID (by decide) (by decide))
                                       (paired_cons pairing _ _ (paired_optional pairing [57, 51, 55, 48] record.auctionID (by decide) (by decide))
                                        (paired_cons pairing _ _ (paired_optional pairing [55, 57, 51, 51] record.routingFirmID (by decide) (by decide))
                                         (paired_cons pairing _ _ (paired_optional pairing [55, 54, 57, 57] record.customGroupID (by decide) (by decide))
                                          (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 57, 55] record.frequentTraderID (by decide) (by decide))
                                           (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 51] record.oRS (by decide) (by decide))
                                            (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 54] record.compression (by decide) (by decide))
                                             (paired_cons pairing _ _ (paired_optional pairing [50, 50, 51, 48, 51] record.floorRoutingInst (by decide) (by decide))
                                              (paired_cons pairing _ _ (paired_optional pairing [50, 50, 49, 48, 48] record.floorDestination (by decide) (by decide))
                                               (paired_cons pairing _ _ (paired_optional pairing [52, 50, 51] record.priceType (by decide) (by decide))
                                                (paired_cons pairing _ _ (paired_optional pairing [57, 52, 54, 53] record.orderOrigin (by decide) (by decide))
                                                 (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48, 49, 50] record.held (by decide) (by decide))
                                                  (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 49, 48] record.fLEXAuctionDuration (by decide) (by decide))
                                                   (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 48, 53] record.fLEXHedgeExecInst (by decide) (by decide))
                                                    (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 48, 56] record.fLEXPreFacilPrice (by decide) (by decide))
                                                     (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 49] record.terminalOperatorId (by decide) (by decide))
                                                      (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 50] record.additionalClientInfo (by decide) (by decide))
                                                       (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 51] record.delta (by decide) (by decide))
                                                        (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 53] record.referencePrice (by decide) (by decide))
                                                         (paired_none pairing)))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure NoAllocs where
  allocQty : Terminated 1  -- tag 80
  clOrdId : Terminated 1  -- tag 11
  account : Option (Terminated 1)  -- tag 1
  clearingOptionalData : Option (Terminated 1)  -- tag 9324
  rule80A : Terminated 1  -- tag 47
  openClose : Terminated 1  -- tag 77
  clearingFirm : Option (Terminated 1)  -- tag 439
  clearingAccount : Option (Terminated 1)  -- tag 440
  giveUpFirmID : Terminated 1  -- tag 9946
  frequentTraderID : Option (Terminated 1)  -- tag 21097
  allocAdditionalClientInfo : Option (Terminated 1)  -- tag 22027

def NoAllocs.parts (record : NoAllocs) : List Part :=
  [Part.required [56, 48] record.allocQty,
   Part.required [49, 49] record.clOrdId,
   Part.optional [49] record.account,
   Part.optional [57, 51, 50, 52] record.clearingOptionalData,
   Part.required [52, 55] record.rule80A,
   Part.required [55, 55] record.openClose,
   Part.optional [52, 51, 57] record.clearingFirm,
   Part.optional [52, 52, 48] record.clearingAccount,
   Part.required [57, 57, 52, 54] record.giveUpFirmID,
   Part.optional [50, 49, 48, 57, 55] record.frequentTraderID,
   Part.optional [50, 50, 48, 50, 55] record.allocAdditionalClientInfo]

def NoAllocs.tags : List (List (List UInt8)) :=
  [[[56, 48]], [[49, 49]], [[49]], [[57, 51, 50, 52]], [[52, 55]], [[55, 55]], [[52, 51, 57]], [[52, 52, 48]], [[57, 57, 52, 54]], [[50, 49, 48, 57, 55]], [[50, 50, 48, 50, 55]]]

theorem NoAllocs.shape (record : NoAllocs) : record.parts.map Part.tags = NoAllocs.tags := rfl

def NoAllocs.decode (tokens : List Token) : Option NoAllocs := do
  let allocQty ← readRequired [56, 48] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let account ← readOptional [49] tokens
  let clearingOptionalData ← readOptional [57, 51, 50, 52] tokens
  let rule80A ← readRequired [52, 55] tokens
  let openClose ← readRequired [55, 55] tokens
  let clearingFirm ← readOptional [52, 51, 57] tokens
  let clearingAccount ← readOptional [52, 52, 48] tokens
  let giveUpFirmID ← readRequired [57, 57, 52, 54] tokens
  let frequentTraderID ← readOptional [50, 49, 48, 57, 55] tokens
  let allocAdditionalClientInfo ← readOptional [50, 50, 48, 50, 55] tokens
  pure { allocQty, clOrdId, account, clearingOptionalData, rule80A, openClose, clearingFirm, clearingAccount, giveUpFirmID, frequentTraderID, allocAdditionalClientInfo }

theorem NoAllocs.decode_agrees (record : NoAllocs) (tokens : List Token)
    (agrees : ∀ tags ∈ NoAllocs.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoAllocs.decode tokens = some record := by
  have distinct : NoAllocs.tags.flatten.Nodup := by decide +kernel
  have allocQty := readRequired_part [56, 48] record.allocQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have clearingOptionalData := readOptional_part [57, 51, 50, 52] record.clearingOptionalData tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have rule80A := readRequired_part [52, 55] record.rule80A tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have openClose := readRequired_part [55, 55] record.openClose tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have clearingFirm := readOptional_part [52, 51, 57] record.clearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have clearingAccount := readOptional_part [52, 52, 48] record.clearingAccount tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have giveUpFirmID := readRequired_part [57, 57, 52, 54] record.giveUpFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have frequentTraderID := readOptional_part [50, 49, 48, 57, 55] record.frequentTraderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have allocAdditionalClientInfo := readOptional_part [50, 50, 48, 50, 55] record.allocAdditionalClientInfo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  simp only [NoAllocs.decode, allocQty, clOrdId, account, clearingOptionalData, rule80A, openClose, clearingFirm, clearingAccount, giveUpFirmID, frequentTraderID, allocAdditionalClientInfo, some_bind] <;> rfl

theorem NoAllocs.taken (record : NoAllocs) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [56, 48] record.allocQty (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [57, 51, 50, 52] record.clearingOptionalData (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [52, 55] record.rule80A (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [55, 55] record.openClose (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [52, 51, 57] record.clearingFirm (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [52, 52, 48] record.clearingAccount (by decide) (by decide))
          (paired_cons pairing _ _ (paired_required pairing [57, 57, 52, 54] record.giveUpFirmID (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 57, 55] record.frequentTraderID (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 55] record.allocAdditionalClientInfo (by decide) (by decide))
             (paired_none pairing)))))))))))

def NoAllocs.members : List (List UInt8) := NoAllocs.tags.flatten

def NoAllocs.encode (entry : NoAllocs) : List Token := encodeParts entry.parts

theorem NoAllocs.decode_encode (entry : NoAllocs) : NoAllocs.decode entry.encode = some entry :=
  NoAllocs.decode_agrees entry _ (fun _ _ => rfl)

theorem NoAllocs.within (entry : NoAllocs) : ∀ token ∈ entry.encode, token.tag ∈ NoAllocs.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoAllocs.shape] at this

theorem NoAllocs.led (entry : NoAllocs) : Lead [56, 48] entry.encode :=
  lead_parts [56, 48] entry.allocQty _ NoAllocs.tags.tail rfl (by decide +kernel)

structure NoSides where
  side : Terminated 1  -- tag 54
  attributedQuote : Option (Terminated 1)  -- tag 9732
  clientID : Option (Terminated 1)  -- tag 109
  targetPartyID : Option (Terminated 1)  -- tag 1462
  preventMatch : Option (Terminated 1)  -- tag 7928
  noAllocs : List NoAllocs  -- tag 78

def NoSides.parts (record : NoSides) : List Part :=
  [Part.required [53, 52] record.side,
   Part.optional [57, 55, 51, 50] record.attributedQuote,
   Part.optional [49, 48, 57] record.clientID,
   Part.optional [49, 52, 54, 50] record.targetPartyID,
   Part.optional [55, 57, 50, 56] record.preventMatch,
   Part.group [55, 56] NoAllocs.members NoAllocs.encode NoAllocs.within record.noAllocs]

def NoSides.tags : List (List (List UInt8)) :=
  [[[53, 52]], [[57, 55, 51, 50]], [[49, 48, 57]], [[49, 52, 54, 50]], [[55, 57, 50, 56]], [55, 56] :: NoAllocs.members]

theorem NoSides.shape (record : NoSides) : record.parts.map Part.tags = NoSides.tags := rfl

def NoSides.decode (tokens : List Token) : Option NoSides := do
  let side ← readRequired [53, 52] tokens
  let attributedQuote ← readOptional [57, 55, 51, 50] tokens
  let clientID ← readOptional [49, 48, 57] tokens
  let targetPartyID ← readOptional [49, 52, 54, 50] tokens
  let preventMatch ← readOptional [55, 57, 50, 56] tokens
  let noAllocs ← readGroup [55, 56] [56, 48] NoAllocs.members NoAllocs.decode tokens
  pure { side, attributedQuote, clientID, targetPartyID, preventMatch, noAllocs }

theorem NoSides.decode_agrees (record : NoSides) (tokens : List Token)
    (agrees : ∀ tags ∈ NoSides.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoSides.decode tokens = some record := by
  have distinct : NoSides.tags.flatten.Nodup := by decide +kernel
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have attributedQuote := readOptional_part [57, 55, 51, 50] record.attributedQuote tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have clientID := readOptional_part [49, 48, 57] record.clientID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have targetPartyID := readOptional_part [49, 52, 54, 50] record.targetPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have preventMatch := readOptional_part [55, 57, 50, 56] record.preventMatch tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have noAllocs := readGroup_part [55, 56] [56, 48] NoAllocs.members NoAllocs.encode NoAllocs.within NoAllocs.decode NoAllocs.decode_encode NoAllocs.led record.noAllocs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  simp only [NoSides.decode, side, attributedQuote, clientID, targetPartyID, preventMatch, noAllocs, some_bind] <;> rfl

theorem NoSides.taken (record : NoSides) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [57, 55, 51, 50] record.attributedQuote (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49, 48, 57] record.clientID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [49, 52, 54, 50] record.targetPartyID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [55, 57, 50, 56] record.preventMatch (by decide) (by decide))
       (paired_cons pairing _ _ (paired_group pairing [55, 56] NoAllocs.members NoAllocs.encode NoAllocs.within (by decide) (by decide) NoAllocs.taken record.noAllocs)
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

structure NewOrderCross where
  possResend : Option (Terminated 1)  -- tag 97
  crossID : Terminated 1  -- tag 548
  crossType : Terminated 1  -- tag 549
  crossPrioritization : Terminated 1  -- tag 550
  noSides : List NoSides  -- tag 552
  routingFirmID : Option (Terminated 1)  -- tag 7933
  execInst : Option (Terminated 1)  -- tag 18
  securityType : Terminated 1  -- tag 167
  maturityMonth : Option (Terminated 1)  -- tag 200
  maturityDay : Option (Terminated 1)  -- tag 205
  putOrCall : Option (Terminated 1)  -- tag 201
  strikePrice : Option (Terminated 1)  -- tag 202
  symbol : Terminated 1  -- tag 55
  orderQty : Terminated 1  -- tag 38
  ordType : Option (Terminated 1)  -- tag 40
  price : Terminated 1  -- tag 44
  autoMatch : Option (Terminated 1)  -- tag 9040
  autoMatchPrice : Option (Terminated 1)  -- tag 9044
  lastPriority : Option (Terminated 1)  -- tag 9849
  priceType : Option (Terminated 1)  -- tag 423
  fLEXAuctionDuration : Option (Terminated 1)  -- tag 21010
  fLEXHedgeExecInst : Option (Terminated 1)  -- tag 21005
  oRS : Option (Terminated 1)  -- tag 22003
  compression : Option (Terminated 1)  -- tag 22006
  equityTradePrice : Option (Terminated 1)  -- tag 22011
  equityTradeSize : Option (Terminated 1)  -- tag 22012
  equityTradeVenue : Option (Terminated 1)  -- tag 22013
  equityBuyClearingFirm : Option (Terminated 1)  -- tag 22014
  equitySellClearingFirm : Option (Terminated 1)  -- tag 22015
  equityTransactTime : Option (Terminated 1)  -- tag 22060
  terminalOperatorId : Option (Terminated 1)  -- tag 22021
  additionalClientInfo : Option (Terminated 1)  -- tag 22022
  delta : Option (Terminated 1)  -- tag 22023
  referencePrice : Option (Terminated 1)  -- tag 22025

def NewOrderCross.parts (record : NewOrderCross) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.required [53, 52, 56] record.crossID,
   Part.required [53, 52, 57] record.crossType,
   Part.required [53, 53, 48] record.crossPrioritization,
   Part.group [53, 53, 50] NoSides.members NoSides.encode NoSides.within record.noSides,
   Part.optional [55, 57, 51, 51] record.routingFirmID,
   Part.optional [49, 56] record.execInst,
   Part.required [49, 54, 55] record.securityType,
   Part.optional [50, 48, 48] record.maturityMonth,
   Part.optional [50, 48, 53] record.maturityDay,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.required [53, 53] record.symbol,
   Part.required [51, 56] record.orderQty,
   Part.optional [52, 48] record.ordType,
   Part.required [52, 52] record.price,
   Part.optional [57, 48, 52, 48] record.autoMatch,
   Part.optional [57, 48, 52, 52] record.autoMatchPrice,
   Part.optional [57, 56, 52, 57] record.lastPriority,
   Part.optional [52, 50, 51] record.priceType,
   Part.optional [50, 49, 48, 49, 48] record.fLEXAuctionDuration,
   Part.optional [50, 49, 48, 48, 53] record.fLEXHedgeExecInst,
   Part.optional [50, 50, 48, 48, 51] record.oRS,
   Part.optional [50, 50, 48, 48, 54] record.compression,
   Part.optional [50, 50, 48, 49, 49] record.equityTradePrice,
   Part.optional [50, 50, 48, 49, 50] record.equityTradeSize,
   Part.optional [50, 50, 48, 49, 51] record.equityTradeVenue,
   Part.optional [50, 50, 48, 49, 52] record.equityBuyClearingFirm,
   Part.optional [50, 50, 48, 49, 53] record.equitySellClearingFirm,
   Part.optional [50, 50, 48, 54, 48] record.equityTransactTime,
   Part.optional [50, 50, 48, 50, 49] record.terminalOperatorId,
   Part.optional [50, 50, 48, 50, 50] record.additionalClientInfo,
   Part.optional [50, 50, 48, 50, 51] record.delta,
   Part.optional [50, 50, 48, 50, 53] record.referencePrice]

def NewOrderCross.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[53, 52, 56]], [[53, 52, 57]], [[53, 53, 48]], [53, 53, 50] :: NoSides.members, [[55, 57, 51, 51]], [[49, 56]], [[49, 54, 55]], [[50, 48, 48]], [[50, 48, 53]], [[50, 48, 49]], [[50, 48, 50]], [[53, 53]], [[51, 56]], [[52, 48]], [[52, 52]], [[57, 48, 52, 48]], [[57, 48, 52, 52]], [[57, 56, 52, 57]], [[52, 50, 51]], [[50, 49, 48, 49, 48]], [[50, 49, 48, 48, 53]], [[50, 50, 48, 48, 51]], [[50, 50, 48, 48, 54]], [[50, 50, 48, 49, 49]], [[50, 50, 48, 49, 50]], [[50, 50, 48, 49, 51]], [[50, 50, 48, 49, 52]], [[50, 50, 48, 49, 53]], [[50, 50, 48, 54, 48]], [[50, 50, 48, 50, 49]], [[50, 50, 48, 50, 50]], [[50, 50, 48, 50, 51]], [[50, 50, 48, 50, 53]]]

theorem NewOrderCross.shape (record : NewOrderCross) : record.parts.map Part.tags = NewOrderCross.tags := rfl

def NewOrderCross.decode (tokens : List Token) : Option NewOrderCross := do
  let possResend ← readOptional [57, 55] tokens
  let crossID ← readRequired [53, 52, 56] tokens
  let crossType ← readRequired [53, 52, 57] tokens
  let crossPrioritization ← readRequired [53, 53, 48] tokens
  let noSides ← readGroup [53, 53, 50] [53, 52] NoSides.members NoSides.decode tokens
  let routingFirmID ← readOptional [55, 57, 51, 51] tokens
  let execInst ← readOptional [49, 56] tokens
  let securityType ← readRequired [49, 54, 55] tokens
  let maturityMonth ← readOptional [50, 48, 48] tokens
  let maturityDay ← readOptional [50, 48, 53] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let symbol ← readRequired [53, 53] tokens
  let orderQty ← readRequired [51, 56] tokens
  let ordType ← readOptional [52, 48] tokens
  let price ← readRequired [52, 52] tokens
  let autoMatch ← readOptional [57, 48, 52, 48] tokens
  let autoMatchPrice ← readOptional [57, 48, 52, 52] tokens
  let lastPriority ← readOptional [57, 56, 52, 57] tokens
  let priceType ← readOptional [52, 50, 51] tokens
  let fLEXAuctionDuration ← readOptional [50, 49, 48, 49, 48] tokens
  let fLEXHedgeExecInst ← readOptional [50, 49, 48, 48, 53] tokens
  let oRS ← readOptional [50, 50, 48, 48, 51] tokens
  let compression ← readOptional [50, 50, 48, 48, 54] tokens
  let equityTradePrice ← readOptional [50, 50, 48, 49, 49] tokens
  let equityTradeSize ← readOptional [50, 50, 48, 49, 50] tokens
  let equityTradeVenue ← readOptional [50, 50, 48, 49, 51] tokens
  let equityBuyClearingFirm ← readOptional [50, 50, 48, 49, 52] tokens
  let equitySellClearingFirm ← readOptional [50, 50, 48, 49, 53] tokens
  let equityTransactTime ← readOptional [50, 50, 48, 54, 48] tokens
  let terminalOperatorId ← readOptional [50, 50, 48, 50, 49] tokens
  let additionalClientInfo ← readOptional [50, 50, 48, 50, 50] tokens
  let delta ← readOptional [50, 50, 48, 50, 51] tokens
  let referencePrice ← readOptional [50, 50, 48, 50, 53] tokens
  pure { possResend, crossID, crossType, crossPrioritization, noSides, routingFirmID, execInst, securityType, maturityMonth, maturityDay, putOrCall, strikePrice, symbol, orderQty, ordType, price, autoMatch, autoMatchPrice, lastPriority, priceType, fLEXAuctionDuration, fLEXHedgeExecInst, oRS, compression, equityTradePrice, equityTradeSize, equityTradeVenue, equityBuyClearingFirm, equitySellClearingFirm, equityTransactTime, terminalOperatorId, additionalClientInfo, delta, referencePrice }

theorem NewOrderCross.decode_agrees (record : NewOrderCross) (tokens : List Token)
    (agrees : ∀ tags ∈ NewOrderCross.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NewOrderCross.decode tokens = some record := by
  have distinct : NewOrderCross.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have crossID := readRequired_part [53, 52, 56] record.crossID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have crossType := readRequired_part [53, 52, 57] record.crossType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have crossPrioritization := readRequired_part [53, 53, 48] record.crossPrioritization tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have noSides := readGroup_part [53, 53, 50] [53, 52] NoSides.members NoSides.encode NoSides.within NoSides.decode NoSides.decode_encode NoSides.led record.noSides tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have routingFirmID := readOptional_part [55, 57, 51, 51] record.routingFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have execInst := readOptional_part [49, 56] record.execInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have securityType := readRequired_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have maturityMonth := readOptional_part [50, 48, 48] record.maturityMonth tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have maturityDay := readOptional_part [50, 48, 53] record.maturityDay tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have orderQty := readRequired_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have ordType := readOptional_part [52, 48] record.ordType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have price := readRequired_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have autoMatch := readOptional_part [57, 48, 52, 48] record.autoMatch tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have autoMatchPrice := readOptional_part [57, 48, 52, 52] record.autoMatchPrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have lastPriority := readOptional_part [57, 56, 52, 57] record.lastPriority tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have priceType := readOptional_part [52, 50, 51] record.priceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have fLEXAuctionDuration := readOptional_part [50, 49, 48, 49, 48] record.fLEXAuctionDuration tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have fLEXHedgeExecInst := readOptional_part [50, 49, 48, 48, 53] record.fLEXHedgeExecInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have oRS := readOptional_part [50, 50, 48, 48, 51] record.oRS tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  have compression := readOptional_part [50, 50, 48, 48, 54] record.compression tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 23 (by decide +kernel)))
  have equityTradePrice := readOptional_part [50, 50, 48, 49, 49] record.equityTradePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 24 (by decide +kernel)))
  have equityTradeSize := readOptional_part [50, 50, 48, 49, 50] record.equityTradeSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 25 (by decide +kernel)))
  have equityTradeVenue := readOptional_part [50, 50, 48, 49, 51] record.equityTradeVenue tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 26 (by decide +kernel)))
  have equityBuyClearingFirm := readOptional_part [50, 50, 48, 49, 52] record.equityBuyClearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 27 (by decide +kernel)))
  have equitySellClearingFirm := readOptional_part [50, 50, 48, 49, 53] record.equitySellClearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 28 (by decide +kernel)))
  have equityTransactTime := readOptional_part [50, 50, 48, 54, 48] record.equityTransactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 29 (by decide +kernel)))
  have terminalOperatorId := readOptional_part [50, 50, 48, 50, 49] record.terminalOperatorId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 30 (by decide +kernel)))
  have additionalClientInfo := readOptional_part [50, 50, 48, 50, 50] record.additionalClientInfo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 31 (by decide +kernel)))
  have delta := readOptional_part [50, 50, 48, 50, 51] record.delta tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 32 (by decide +kernel)))
  have referencePrice := readOptional_part [50, 50, 48, 50, 53] record.referencePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 33 (by decide +kernel)))
  simp only [NewOrderCross.decode, possResend, crossID, crossType, crossPrioritization, noSides, routingFirmID, execInst, securityType, maturityMonth, maturityDay, putOrCall, strikePrice, symbol, orderQty, ordType, price, autoMatch, autoMatchPrice, lastPriority, priceType, fLEXAuctionDuration, fLEXHedgeExecInst, oRS, compression, equityTradePrice, equityTradeSize, equityTradeVenue, equityBuyClearingFirm, equitySellClearingFirm, equityTransactTime, terminalOperatorId, additionalClientInfo, delta, referencePrice, some_bind] <;> rfl

theorem NewOrderCross.taken (record : NewOrderCross) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [53, 52, 56] record.crossID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 52, 57] record.crossType (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 53, 48] record.crossPrioritization (by decide) (by decide))
      (paired_cons pairing _ _ (paired_group pairing [53, 53, 50] NoSides.members NoSides.encode NoSides.within (by decide) (by decide) NoSides.taken record.noSides)
       (paired_cons pairing _ _ (paired_optional pairing [55, 57, 51, 51] record.routingFirmID (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [49, 56] record.execInst (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [49, 54, 55] record.securityType (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48] record.maturityMonth (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 48, 53] record.maturityDay (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
              (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
               (paired_cons pairing _ _ (paired_required pairing [51, 56] record.orderQty (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [52, 48] record.ordType (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_required pairing [52, 52] record.price (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [57, 48, 52, 48] record.autoMatch (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [57, 48, 52, 52] record.autoMatchPrice (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [57, 56, 52, 57] record.lastPriority (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [52, 50, 51] record.priceType (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 49, 48] record.fLEXAuctionDuration (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 48, 53] record.fLEXHedgeExecInst (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 51] record.oRS (by decide) (by decide))
                         (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 54] record.compression (by decide) (by decide))
                          (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 49] record.equityTradePrice (by decide) (by decide))
                           (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 50] record.equityTradeSize (by decide) (by decide))
                            (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 51] record.equityTradeVenue (by decide) (by decide))
                             (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 52] record.equityBuyClearingFirm (by decide) (by decide))
                              (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 53] record.equitySellClearingFirm (by decide) (by decide))
                               (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 54, 48] record.equityTransactTime (by decide) (by decide))
                                (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 49] record.terminalOperatorId (by decide) (by decide))
                                 (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 50] record.additionalClientInfo (by decide) (by decide))
                                  (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 51] record.delta (by decide) (by decide))
                                   (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 53] record.referencePrice (by decide) (by decide))
                                    (paired_none pairing))))))))))))))))))))))))))))))))))

structure NoAllocsMultileg where
  allocQty : Terminated 1  -- tag 80
  clOrdId : Terminated 1  -- tag 11
  account : Option (Terminated 1)  -- tag 1
  clearingOptionalData : Option (Terminated 1)  -- tag 9324
  rule80A : Terminated 1  -- tag 47
  clearingFirm : Option (Terminated 1)  -- tag 439
  clearingAccount : Option (Terminated 1)  -- tag 440
  giveUpFirmID : Terminated 1  -- tag 9946
  equityPartyID : Option (Terminated 1)  -- tag 22008
  equityLegShortSell : Option (Terminated 1)  -- tag 22624
  frequentTraderID : Option (Terminated 1)  -- tag 21097
  legPositionEffects : Terminated 1  -- tag 22019
  allocAdditionalClientInfo : Option (Terminated 1)  -- tag 22027
  oEOID : Option (Terminated 1)  -- tag 25004
  cTICode : Option (Terminated 1)  -- tag 9702
  manualOrderIndicator : Option (Terminated 1)  -- tag 1028
  futuresSenderLocationID : Option (Terminated 1)  -- tag 25030
  futuresAccount : Option (Terminated 1)  -- tag 25027
  futuresEFID : Option (Terminated 1)  -- tag 25028
  futuresCapacity : Option (Terminated 1)  -- tag 25029

def NoAllocsMultileg.parts (record : NoAllocsMultileg) : List Part :=
  [Part.required [56, 48] record.allocQty,
   Part.required [49, 49] record.clOrdId,
   Part.optional [49] record.account,
   Part.optional [57, 51, 50, 52] record.clearingOptionalData,
   Part.required [52, 55] record.rule80A,
   Part.optional [52, 51, 57] record.clearingFirm,
   Part.optional [52, 52, 48] record.clearingAccount,
   Part.required [57, 57, 52, 54] record.giveUpFirmID,
   Part.optional [50, 50, 48, 48, 56] record.equityPartyID,
   Part.optional [50, 50, 54, 50, 52] record.equityLegShortSell,
   Part.optional [50, 49, 48, 57, 55] record.frequentTraderID,
   Part.required [50, 50, 48, 49, 57] record.legPositionEffects,
   Part.optional [50, 50, 48, 50, 55] record.allocAdditionalClientInfo,
   Part.optional [50, 53, 48, 48, 52] record.oEOID,
   Part.optional [57, 55, 48, 50] record.cTICode,
   Part.optional [49, 48, 50, 56] record.manualOrderIndicator,
   Part.optional [50, 53, 48, 51, 48] record.futuresSenderLocationID,
   Part.optional [50, 53, 48, 50, 55] record.futuresAccount,
   Part.optional [50, 53, 48, 50, 56] record.futuresEFID,
   Part.optional [50, 53, 48, 50, 57] record.futuresCapacity]

def NoAllocsMultileg.tags : List (List (List UInt8)) :=
  [[[56, 48]], [[49, 49]], [[49]], [[57, 51, 50, 52]], [[52, 55]], [[52, 51, 57]], [[52, 52, 48]], [[57, 57, 52, 54]], [[50, 50, 48, 48, 56]], [[50, 50, 54, 50, 52]], [[50, 49, 48, 57, 55]], [[50, 50, 48, 49, 57]], [[50, 50, 48, 50, 55]], [[50, 53, 48, 48, 52]], [[57, 55, 48, 50]], [[49, 48, 50, 56]], [[50, 53, 48, 51, 48]], [[50, 53, 48, 50, 55]], [[50, 53, 48, 50, 56]], [[50, 53, 48, 50, 57]]]

theorem NoAllocsMultileg.shape (record : NoAllocsMultileg) : record.parts.map Part.tags = NoAllocsMultileg.tags := rfl

def NoAllocsMultileg.decode (tokens : List Token) : Option NoAllocsMultileg := do
  let allocQty ← readRequired [56, 48] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let account ← readOptional [49] tokens
  let clearingOptionalData ← readOptional [57, 51, 50, 52] tokens
  let rule80A ← readRequired [52, 55] tokens
  let clearingFirm ← readOptional [52, 51, 57] tokens
  let clearingAccount ← readOptional [52, 52, 48] tokens
  let giveUpFirmID ← readRequired [57, 57, 52, 54] tokens
  let equityPartyID ← readOptional [50, 50, 48, 48, 56] tokens
  let equityLegShortSell ← readOptional [50, 50, 54, 50, 52] tokens
  let frequentTraderID ← readOptional [50, 49, 48, 57, 55] tokens
  let legPositionEffects ← readRequired [50, 50, 48, 49, 57] tokens
  let allocAdditionalClientInfo ← readOptional [50, 50, 48, 50, 55] tokens
  let oEOID ← readOptional [50, 53, 48, 48, 52] tokens
  let cTICode ← readOptional [57, 55, 48, 50] tokens
  let manualOrderIndicator ← readOptional [49, 48, 50, 56] tokens
  let futuresSenderLocationID ← readOptional [50, 53, 48, 51, 48] tokens
  let futuresAccount ← readOptional [50, 53, 48, 50, 55] tokens
  let futuresEFID ← readOptional [50, 53, 48, 50, 56] tokens
  let futuresCapacity ← readOptional [50, 53, 48, 50, 57] tokens
  pure { allocQty, clOrdId, account, clearingOptionalData, rule80A, clearingFirm, clearingAccount, giveUpFirmID, equityPartyID, equityLegShortSell, frequentTraderID, legPositionEffects, allocAdditionalClientInfo, oEOID, cTICode, manualOrderIndicator, futuresSenderLocationID, futuresAccount, futuresEFID, futuresCapacity }

theorem NoAllocsMultileg.decode_agrees (record : NoAllocsMultileg) (tokens : List Token)
    (agrees : ∀ tags ∈ NoAllocsMultileg.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoAllocsMultileg.decode tokens = some record := by
  have distinct : NoAllocsMultileg.tags.flatten.Nodup := by decide +kernel
  have allocQty := readRequired_part [56, 48] record.allocQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have clearingOptionalData := readOptional_part [57, 51, 50, 52] record.clearingOptionalData tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have rule80A := readRequired_part [52, 55] record.rule80A tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have clearingFirm := readOptional_part [52, 51, 57] record.clearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have clearingAccount := readOptional_part [52, 52, 48] record.clearingAccount tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have giveUpFirmID := readRequired_part [57, 57, 52, 54] record.giveUpFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have equityPartyID := readOptional_part [50, 50, 48, 48, 56] record.equityPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have equityLegShortSell := readOptional_part [50, 50, 54, 50, 52] record.equityLegShortSell tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have frequentTraderID := readOptional_part [50, 49, 48, 57, 55] record.frequentTraderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have legPositionEffects := readRequired_part [50, 50, 48, 49, 57] record.legPositionEffects tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have allocAdditionalClientInfo := readOptional_part [50, 50, 48, 50, 55] record.allocAdditionalClientInfo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have oEOID := readOptional_part [50, 53, 48, 48, 52] record.oEOID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have cTICode := readOptional_part [57, 55, 48, 50] record.cTICode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have manualOrderIndicator := readOptional_part [49, 48, 50, 56] record.manualOrderIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have futuresSenderLocationID := readOptional_part [50, 53, 48, 51, 48] record.futuresSenderLocationID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have futuresAccount := readOptional_part [50, 53, 48, 50, 55] record.futuresAccount tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have futuresEFID := readOptional_part [50, 53, 48, 50, 56] record.futuresEFID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have futuresCapacity := readOptional_part [50, 53, 48, 50, 57] record.futuresCapacity tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  simp only [NoAllocsMultileg.decode, allocQty, clOrdId, account, clearingOptionalData, rule80A, clearingFirm, clearingAccount, giveUpFirmID, equityPartyID, equityLegShortSell, frequentTraderID, legPositionEffects, allocAdditionalClientInfo, oEOID, cTICode, manualOrderIndicator, futuresSenderLocationID, futuresAccount, futuresEFID, futuresCapacity, some_bind] <;> rfl

theorem NoAllocsMultileg.taken (record : NoAllocsMultileg) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [56, 48] record.allocQty (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [57, 51, 50, 52] record.clearingOptionalData (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [52, 55] record.rule80A (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [52, 51, 57] record.clearingFirm (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [52, 52, 48] record.clearingAccount (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [57, 57, 52, 54] record.giveUpFirmID (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 56] record.equityPartyID (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 50, 54, 50, 52] record.equityLegShortSell (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 57, 55] record.frequentTraderID (by decide) (by decide))
             (paired_cons pairing _ _ (paired_required pairing [50, 50, 48, 49, 57] record.legPositionEffects (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 55] record.allocAdditionalClientInfo (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 48, 52] record.oEOID (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [57, 55, 48, 50] record.cTICode (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [49, 48, 50, 56] record.manualOrderIndicator (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 51, 48] record.futuresSenderLocationID (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 50, 55] record.futuresAccount (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 50, 56] record.futuresEFID (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 50, 57] record.futuresCapacity (by decide) (by decide))
                      (paired_none pairing))))))))))))))))))))

def NoAllocsMultileg.members : List (List UInt8) := NoAllocsMultileg.tags.flatten

def NoAllocsMultileg.encode (entry : NoAllocsMultileg) : List Token := encodeParts entry.parts

theorem NoAllocsMultileg.decode_encode (entry : NoAllocsMultileg) : NoAllocsMultileg.decode entry.encode = some entry :=
  NoAllocsMultileg.decode_agrees entry _ (fun _ _ => rfl)

theorem NoAllocsMultileg.within (entry : NoAllocsMultileg) : ∀ token ∈ entry.encode, token.tag ∈ NoAllocsMultileg.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoAllocsMultileg.shape] at this

theorem NoAllocsMultileg.led (entry : NoAllocsMultileg) : Lead [56, 48] entry.encode :=
  lead_parts [56, 48] entry.allocQty _ NoAllocsMultileg.tags.tail rfl (by decide +kernel)

structure NoSidesMultileg where
  noAllocsMultileg : List NoAllocsMultileg  -- tag 78

def NoSidesMultileg.parts (record : NoSidesMultileg) : List Part :=
  [Part.groupLed [55, 56] NoAllocsMultileg.members NoAllocsMultileg.encode NoAllocsMultileg.within record.noAllocsMultileg]

def NoSidesMultileg.tags : List (List (List UInt8)) :=
  [[55, 56] :: NoAllocsMultileg.members]

theorem NoSidesMultileg.shape (record : NoSidesMultileg) : record.parts.map Part.tags = NoSidesMultileg.tags := rfl

def NoSidesMultileg.decode (tokens : List Token) : Option NoSidesMultileg := do
  let noAllocsMultileg ← readGroup [55, 56] [56, 48] NoAllocsMultileg.members NoAllocsMultileg.decode tokens
  pure { noAllocsMultileg }

theorem NoSidesMultileg.decode_agrees (record : NoSidesMultileg) (tokens : List Token)
    (agrees : ∀ tags ∈ NoSidesMultileg.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoSidesMultileg.decode tokens = some record := by
  have distinct : NoSidesMultileg.tags.flatten.Nodup := by decide +kernel
  have noAllocsMultileg := readGroup_partLed [55, 56] [56, 48] NoAllocsMultileg.members NoAllocsMultileg.encode NoAllocsMultileg.within NoAllocsMultileg.decode NoAllocsMultileg.decode_encode NoAllocsMultileg.led record.noAllocsMultileg tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  simp only [NoSidesMultileg.decode, noAllocsMultileg, some_bind] <;> rfl

theorem NoSidesMultileg.taken (record : NoSidesMultileg) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_groupLed pairing [55, 56] NoAllocsMultileg.members NoAllocsMultileg.encode NoAllocsMultileg.within (by decide) (by decide) NoAllocsMultileg.taken record.noAllocsMultileg)
   (paired_none pairing)

def NoSidesMultileg.members : List (List UInt8) := NoSidesMultileg.tags.flatten

def NoSidesMultileg.encode (entry : NoSidesMultileg) : List Token := encodeParts entry.parts

theorem NoSidesMultileg.decode_encode (entry : NoSidesMultileg) : NoSidesMultileg.decode entry.encode = some entry :=
  NoSidesMultileg.decode_agrees entry _ (fun _ _ => rfl)

theorem NoSidesMultileg.within (entry : NoSidesMultileg) : ∀ token ∈ entry.encode, token.tag ∈ NoSidesMultileg.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoSidesMultileg.shape] at this

theorem NoSidesMultileg.led (entry : NoSidesMultileg) : Lead [55, 56] entry.encode :=
  lead_groupLed [55, 56] NoAllocsMultileg.members NoAllocsMultileg.encode NoAllocsMultileg.within entry.noAllocsMultileg _ NoSidesMultileg.tags.tail rfl (by decide +kernel) (by decide +kernel)

structure NoLegs where
  legRefID : Terminated 1  -- tag 654
  legSymbol : Terminated 1  -- tag 600
  legCFICode : Option (Terminated 1)  -- tag 608
  legMaturityDate : Option (Terminated 1)  -- tag 611
  legStrikePrice : Option (Terminated 1)  -- tag 612
  legRatioQty : Terminated 1  -- tag 623
  legSide : Terminated 1  -- tag 624
  legPrice : Option (Terminated 1)  -- tag 566
  legPositionEffect : Terminated 1  -- tag 564
  legDelta : Option (Terminated 1)  -- tag 22024

def NoLegs.parts (record : NoLegs) : List Part :=
  [Part.required [54, 53, 52] record.legRefID,
   Part.required [54, 48, 48] record.legSymbol,
   Part.optional [54, 48, 56] record.legCFICode,
   Part.optional [54, 49, 49] record.legMaturityDate,
   Part.optional [54, 49, 50] record.legStrikePrice,
   Part.required [54, 50, 51] record.legRatioQty,
   Part.required [54, 50, 52] record.legSide,
   Part.optional [53, 54, 54] record.legPrice,
   Part.required [53, 54, 52] record.legPositionEffect,
   Part.optional [50, 50, 48, 50, 52] record.legDelta]

def NoLegs.tags : List (List (List UInt8)) :=
  [[[54, 53, 52]], [[54, 48, 48]], [[54, 48, 56]], [[54, 49, 49]], [[54, 49, 50]], [[54, 50, 51]], [[54, 50, 52]], [[53, 54, 54]], [[53, 54, 52]], [[50, 50, 48, 50, 52]]]

theorem NoLegs.shape (record : NoLegs) : record.parts.map Part.tags = NoLegs.tags := rfl

def NoLegs.decode (tokens : List Token) : Option NoLegs := do
  let legRefID ← readRequired [54, 53, 52] tokens
  let legSymbol ← readRequired [54, 48, 48] tokens
  let legCFICode ← readOptional [54, 48, 56] tokens
  let legMaturityDate ← readOptional [54, 49, 49] tokens
  let legStrikePrice ← readOptional [54, 49, 50] tokens
  let legRatioQty ← readRequired [54, 50, 51] tokens
  let legSide ← readRequired [54, 50, 52] tokens
  let legPrice ← readOptional [53, 54, 54] tokens
  let legPositionEffect ← readRequired [53, 54, 52] tokens
  let legDelta ← readOptional [50, 50, 48, 50, 52] tokens
  pure { legRefID, legSymbol, legCFICode, legMaturityDate, legStrikePrice, legRatioQty, legSide, legPrice, legPositionEffect, legDelta }

theorem NoLegs.decode_agrees (record : NoLegs) (tokens : List Token)
    (agrees : ∀ tags ∈ NoLegs.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NoLegs.decode tokens = some record := by
  have distinct : NoLegs.tags.flatten.Nodup := by decide +kernel
  have legRefID := readRequired_part [54, 53, 52] record.legRefID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have legSymbol := readRequired_part [54, 48, 48] record.legSymbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have legCFICode := readOptional_part [54, 48, 56] record.legCFICode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have legMaturityDate := readOptional_part [54, 49, 49] record.legMaturityDate tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have legStrikePrice := readOptional_part [54, 49, 50] record.legStrikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have legRatioQty := readRequired_part [54, 50, 51] record.legRatioQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have legSide := readRequired_part [54, 50, 52] record.legSide tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have legPrice := readOptional_part [53, 54, 54] record.legPrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have legPositionEffect := readRequired_part [53, 54, 52] record.legPositionEffect tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have legDelta := readOptional_part [50, 50, 48, 50, 52] record.legDelta tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  simp only [NoLegs.decode, legRefID, legSymbol, legCFICode, legMaturityDate, legStrikePrice, legRatioQty, legSide, legPrice, legPositionEffect, legDelta, some_bind] <;> rfl

theorem NoLegs.taken (record : NoLegs) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [54, 53, 52] record.legRefID (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [54, 48, 48] record.legSymbol (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [54, 48, 56] record.legCFICode (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [54, 49, 49] record.legMaturityDate (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [54, 49, 50] record.legStrikePrice (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [54, 50, 51] record.legRatioQty (by decide) (by decide))
        (paired_cons pairing _ _ (paired_required pairing [54, 50, 52] record.legSide (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [53, 54, 54] record.legPrice (by decide) (by decide))
          (paired_cons pairing _ _ (paired_required pairing [53, 54, 52] record.legPositionEffect (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 52] record.legDelta (by decide) (by decide))
            (paired_none pairing))))))))))

def NoLegs.members : List (List UInt8) := NoLegs.tags.flatten

def NoLegs.encode (entry : NoLegs) : List Token := encodeParts entry.parts

theorem NoLegs.decode_encode (entry : NoLegs) : NoLegs.decode entry.encode = some entry :=
  NoLegs.decode_agrees entry _ (fun _ _ => rfl)

theorem NoLegs.within (entry : NoLegs) : ∀ token ∈ entry.encode, token.tag ∈ NoLegs.members := by
  intro token inside
  have := encodeParts_within entry.parts token inside
  rwa [NoLegs.shape] at this

theorem NoLegs.led (entry : NoLegs) : Lead [54, 53, 52] entry.encode :=
  lead_parts [54, 53, 52] entry.legRefID _ NoLegs.tags.tail rfl (by decide +kernel)

structure NewOrderCrossMultileg where
  possResend : Option (Terminated 1)  -- tag 97
  crossID : Terminated 1  -- tag 548
  crossType : Terminated 1  -- tag 549
  side : Terminated 1  -- tag 54
  symbol : Terminated 1  -- tag 55
  orderQty : Terminated 1  -- tag 38
  ordType : Option (Terminated 1)  -- tag 40
  price : Terminated 1  -- tag 44
  noSidesMultileg : List NoSidesMultileg  -- tag 552
  noLegs : List NoLegs  -- tag 555
  routingFirmID : Option (Terminated 1)  -- tag 7933
  drillThruProtection : Option (Terminated 1)  -- tag 6253
  priceType : Option (Terminated 1)  -- tag 423
  autoMatch : Option (Terminated 1)  -- tag 9040
  autoMatchPrice : Option (Terminated 1)  -- tag 9044
  attributedQuote : Option (Terminated 1)  -- tag 9732
  clientID : Option (Terminated 1)  -- tag 109
  targetPartyID : Option (Terminated 1)  -- tag 1462
  preventMatch : Option (Terminated 1)  -- tag 7928
  lastPriority : Option (Terminated 1)  -- tag 9849
  fLEXAuctionDuration : Option (Terminated 1)  -- tag 21010
  fLEXHedgeExecInst : Option (Terminated 1)  -- tag 21005
  oRS : Option (Terminated 1)  -- tag 22003
  compression : Option (Terminated 1)  -- tag 22006
  equityTradePrice : Option (Terminated 1)  -- tag 22011
  equityTradeSize : Option (Terminated 1)  -- tag 22012
  equityTradeVenue : Option (Terminated 1)  -- tag 22013
  equityBuyClearingFirm : Option (Terminated 1)  -- tag 22014
  equitySellClearingFirm : Option (Terminated 1)  -- tag 22015
  equityExDestination : Option (Terminated 1)  -- tag 22016
  crossInitiator : Terminated 1  -- tag 22026
  crossOnBehalfOfID : Option (Terminated 1)  -- tag 22028
  equityTransactTime : Option (Terminated 1)  -- tag 22060
  terminalOperatorId : Option (Terminated 1)  -- tag 22021
  additionalClientInfo : Option (Terminated 1)  -- tag 22022
  referencePrice : Option (Terminated 1)  -- tag 22025

def NewOrderCrossMultileg.parts (record : NewOrderCrossMultileg) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.required [53, 52, 56] record.crossID,
   Part.required [53, 52, 57] record.crossType,
   Part.required [53, 52] record.side,
   Part.required [53, 53] record.symbol,
   Part.required [51, 56] record.orderQty,
   Part.optional [52, 48] record.ordType,
   Part.required [52, 52] record.price,
   Part.group [53, 53, 50] NoSidesMultileg.members NoSidesMultileg.encode NoSidesMultileg.within record.noSidesMultileg,
   Part.group [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within record.noLegs,
   Part.optional [55, 57, 51, 51] record.routingFirmID,
   Part.optional [54, 50, 53, 51] record.drillThruProtection,
   Part.optional [52, 50, 51] record.priceType,
   Part.optional [57, 48, 52, 48] record.autoMatch,
   Part.optional [57, 48, 52, 52] record.autoMatchPrice,
   Part.optional [57, 55, 51, 50] record.attributedQuote,
   Part.optional [49, 48, 57] record.clientID,
   Part.optional [49, 52, 54, 50] record.targetPartyID,
   Part.optional [55, 57, 50, 56] record.preventMatch,
   Part.optional [57, 56, 52, 57] record.lastPriority,
   Part.optional [50, 49, 48, 49, 48] record.fLEXAuctionDuration,
   Part.optional [50, 49, 48, 48, 53] record.fLEXHedgeExecInst,
   Part.optional [50, 50, 48, 48, 51] record.oRS,
   Part.optional [50, 50, 48, 48, 54] record.compression,
   Part.optional [50, 50, 48, 49, 49] record.equityTradePrice,
   Part.optional [50, 50, 48, 49, 50] record.equityTradeSize,
   Part.optional [50, 50, 48, 49, 51] record.equityTradeVenue,
   Part.optional [50, 50, 48, 49, 52] record.equityBuyClearingFirm,
   Part.optional [50, 50, 48, 49, 53] record.equitySellClearingFirm,
   Part.optional [50, 50, 48, 49, 54] record.equityExDestination,
   Part.required [50, 50, 48, 50, 54] record.crossInitiator,
   Part.optional [50, 50, 48, 50, 56] record.crossOnBehalfOfID,
   Part.optional [50, 50, 48, 54, 48] record.equityTransactTime,
   Part.optional [50, 50, 48, 50, 49] record.terminalOperatorId,
   Part.optional [50, 50, 48, 50, 50] record.additionalClientInfo,
   Part.optional [50, 50, 48, 50, 53] record.referencePrice]

def NewOrderCrossMultileg.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[53, 52, 56]], [[53, 52, 57]], [[53, 52]], [[53, 53]], [[51, 56]], [[52, 48]], [[52, 52]], [53, 53, 50] :: NoSidesMultileg.members, [53, 53, 53] :: NoLegs.members, [[55, 57, 51, 51]], [[54, 50, 53, 51]], [[52, 50, 51]], [[57, 48, 52, 48]], [[57, 48, 52, 52]], [[57, 55, 51, 50]], [[49, 48, 57]], [[49, 52, 54, 50]], [[55, 57, 50, 56]], [[57, 56, 52, 57]], [[50, 49, 48, 49, 48]], [[50, 49, 48, 48, 53]], [[50, 50, 48, 48, 51]], [[50, 50, 48, 48, 54]], [[50, 50, 48, 49, 49]], [[50, 50, 48, 49, 50]], [[50, 50, 48, 49, 51]], [[50, 50, 48, 49, 52]], [[50, 50, 48, 49, 53]], [[50, 50, 48, 49, 54]], [[50, 50, 48, 50, 54]], [[50, 50, 48, 50, 56]], [[50, 50, 48, 54, 48]], [[50, 50, 48, 50, 49]], [[50, 50, 48, 50, 50]], [[50, 50, 48, 50, 53]]]

theorem NewOrderCrossMultileg.shape (record : NewOrderCrossMultileg) : record.parts.map Part.tags = NewOrderCrossMultileg.tags := rfl

def NewOrderCrossMultileg.decode (tokens : List Token) : Option NewOrderCrossMultileg := do
  let possResend ← readOptional [57, 55] tokens
  let crossID ← readRequired [53, 52, 56] tokens
  let crossType ← readRequired [53, 52, 57] tokens
  let side ← readRequired [53, 52] tokens
  let symbol ← readRequired [53, 53] tokens
  let orderQty ← readRequired [51, 56] tokens
  let ordType ← readOptional [52, 48] tokens
  let price ← readRequired [52, 52] tokens
  let noSidesMultileg ← readGroup [53, 53, 50] [55, 56] NoSidesMultileg.members NoSidesMultileg.decode tokens
  let noLegs ← readGroup [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.decode tokens
  let routingFirmID ← readOptional [55, 57, 51, 51] tokens
  let drillThruProtection ← readOptional [54, 50, 53, 51] tokens
  let priceType ← readOptional [52, 50, 51] tokens
  let autoMatch ← readOptional [57, 48, 52, 48] tokens
  let autoMatchPrice ← readOptional [57, 48, 52, 52] tokens
  let attributedQuote ← readOptional [57, 55, 51, 50] tokens
  let clientID ← readOptional [49, 48, 57] tokens
  let targetPartyID ← readOptional [49, 52, 54, 50] tokens
  let preventMatch ← readOptional [55, 57, 50, 56] tokens
  let lastPriority ← readOptional [57, 56, 52, 57] tokens
  let fLEXAuctionDuration ← readOptional [50, 49, 48, 49, 48] tokens
  let fLEXHedgeExecInst ← readOptional [50, 49, 48, 48, 53] tokens
  let oRS ← readOptional [50, 50, 48, 48, 51] tokens
  let compression ← readOptional [50, 50, 48, 48, 54] tokens
  let equityTradePrice ← readOptional [50, 50, 48, 49, 49] tokens
  let equityTradeSize ← readOptional [50, 50, 48, 49, 50] tokens
  let equityTradeVenue ← readOptional [50, 50, 48, 49, 51] tokens
  let equityBuyClearingFirm ← readOptional [50, 50, 48, 49, 52] tokens
  let equitySellClearingFirm ← readOptional [50, 50, 48, 49, 53] tokens
  let equityExDestination ← readOptional [50, 50, 48, 49, 54] tokens
  let crossInitiator ← readRequired [50, 50, 48, 50, 54] tokens
  let crossOnBehalfOfID ← readOptional [50, 50, 48, 50, 56] tokens
  let equityTransactTime ← readOptional [50, 50, 48, 54, 48] tokens
  let terminalOperatorId ← readOptional [50, 50, 48, 50, 49] tokens
  let additionalClientInfo ← readOptional [50, 50, 48, 50, 50] tokens
  let referencePrice ← readOptional [50, 50, 48, 50, 53] tokens
  pure { possResend, crossID, crossType, side, symbol, orderQty, ordType, price, noSidesMultileg, noLegs, routingFirmID, drillThruProtection, priceType, autoMatch, autoMatchPrice, attributedQuote, clientID, targetPartyID, preventMatch, lastPriority, fLEXAuctionDuration, fLEXHedgeExecInst, oRS, compression, equityTradePrice, equityTradeSize, equityTradeVenue, equityBuyClearingFirm, equitySellClearingFirm, equityExDestination, crossInitiator, crossOnBehalfOfID, equityTransactTime, terminalOperatorId, additionalClientInfo, referencePrice }

theorem NewOrderCrossMultileg.decode_agrees (record : NewOrderCrossMultileg) (tokens : List Token)
    (agrees : ∀ tags ∈ NewOrderCrossMultileg.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NewOrderCrossMultileg.decode tokens = some record := by
  have distinct : NewOrderCrossMultileg.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have crossID := readRequired_part [53, 52, 56] record.crossID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have crossType := readRequired_part [53, 52, 57] record.crossType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have orderQty := readRequired_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have ordType := readOptional_part [52, 48] record.ordType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have price := readRequired_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have noSidesMultileg := readGroup_part [53, 53, 50] [55, 56] NoSidesMultileg.members NoSidesMultileg.encode NoSidesMultileg.within NoSidesMultileg.decode NoSidesMultileg.decode_encode NoSidesMultileg.led record.noSidesMultileg tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have noLegs := readGroup_part [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.encode NoLegs.within NoLegs.decode NoLegs.decode_encode NoLegs.led record.noLegs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have routingFirmID := readOptional_part [55, 57, 51, 51] record.routingFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have drillThruProtection := readOptional_part [54, 50, 53, 51] record.drillThruProtection tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have priceType := readOptional_part [52, 50, 51] record.priceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have autoMatch := readOptional_part [57, 48, 52, 48] record.autoMatch tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have autoMatchPrice := readOptional_part [57, 48, 52, 52] record.autoMatchPrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have attributedQuote := readOptional_part [57, 55, 51, 50] record.attributedQuote tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have clientID := readOptional_part [49, 48, 57] record.clientID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have targetPartyID := readOptional_part [49, 52, 54, 50] record.targetPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have preventMatch := readOptional_part [55, 57, 50, 56] record.preventMatch tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have lastPriority := readOptional_part [57, 56, 52, 57] record.lastPriority tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have fLEXAuctionDuration := readOptional_part [50, 49, 48, 49, 48] record.fLEXAuctionDuration tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have fLEXHedgeExecInst := readOptional_part [50, 49, 48, 48, 53] record.fLEXHedgeExecInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have oRS := readOptional_part [50, 50, 48, 48, 51] record.oRS tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  have compression := readOptional_part [50, 50, 48, 48, 54] record.compression tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 23 (by decide +kernel)))
  have equityTradePrice := readOptional_part [50, 50, 48, 49, 49] record.equityTradePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 24 (by decide +kernel)))
  have equityTradeSize := readOptional_part [50, 50, 48, 49, 50] record.equityTradeSize tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 25 (by decide +kernel)))
  have equityTradeVenue := readOptional_part [50, 50, 48, 49, 51] record.equityTradeVenue tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 26 (by decide +kernel)))
  have equityBuyClearingFirm := readOptional_part [50, 50, 48, 49, 52] record.equityBuyClearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 27 (by decide +kernel)))
  have equitySellClearingFirm := readOptional_part [50, 50, 48, 49, 53] record.equitySellClearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 28 (by decide +kernel)))
  have equityExDestination := readOptional_part [50, 50, 48, 49, 54] record.equityExDestination tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 29 (by decide +kernel)))
  have crossInitiator := readRequired_part [50, 50, 48, 50, 54] record.crossInitiator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 30 (by decide +kernel)))
  have crossOnBehalfOfID := readOptional_part [50, 50, 48, 50, 56] record.crossOnBehalfOfID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 31 (by decide +kernel)))
  have equityTransactTime := readOptional_part [50, 50, 48, 54, 48] record.equityTransactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 32 (by decide +kernel)))
  have terminalOperatorId := readOptional_part [50, 50, 48, 50, 49] record.terminalOperatorId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 33 (by decide +kernel)))
  have additionalClientInfo := readOptional_part [50, 50, 48, 50, 50] record.additionalClientInfo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 34 (by decide +kernel)))
  have referencePrice := readOptional_part [50, 50, 48, 50, 53] record.referencePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 35 (by decide +kernel)))
  simp only [NewOrderCrossMultileg.decode, possResend, crossID, crossType, side, symbol, orderQty, ordType, price, noSidesMultileg, noLegs, routingFirmID, drillThruProtection, priceType, autoMatch, autoMatchPrice, attributedQuote, clientID, targetPartyID, preventMatch, lastPriority, fLEXAuctionDuration, fLEXHedgeExecInst, oRS, compression, equityTradePrice, equityTradeSize, equityTradeVenue, equityBuyClearingFirm, equitySellClearingFirm, equityExDestination, crossInitiator, crossOnBehalfOfID, equityTransactTime, terminalOperatorId, additionalClientInfo, referencePrice, some_bind] <;> rfl

theorem NewOrderCrossMultileg.taken (record : NewOrderCrossMultileg) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [53, 52, 56] record.crossID (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 52, 57] record.crossType (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [51, 56] record.orderQty (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [52, 48] record.ordType (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [52, 52] record.price (by decide) (by decide))
          (paired_cons pairing _ _ (paired_group pairing [53, 53, 50] NoSidesMultileg.members NoSidesMultileg.encode NoSidesMultileg.within (by decide) (by decide) NoSidesMultileg.taken record.noSidesMultileg)
           (paired_cons pairing _ _ (paired_group pairing [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within (by decide) (by decide) NoLegs.taken record.noLegs)
            (paired_cons pairing _ _ (paired_optional pairing [55, 57, 51, 51] record.routingFirmID (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [54, 50, 53, 51] record.drillThruProtection (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [52, 50, 51] record.priceType (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [57, 48, 52, 48] record.autoMatch (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [57, 48, 52, 52] record.autoMatchPrice (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [57, 55, 51, 50] record.attributedQuote (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [49, 48, 57] record.clientID (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [49, 52, 54, 50] record.targetPartyID (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [55, 57, 50, 56] record.preventMatch (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [57, 56, 52, 57] record.lastPriority (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 49, 48] record.fLEXAuctionDuration (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 48, 53] record.fLEXHedgeExecInst (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 51] record.oRS (by decide) (by decide))
                         (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 54] record.compression (by decide) (by decide))
                          (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 49] record.equityTradePrice (by decide) (by decide))
                           (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 50] record.equityTradeSize (by decide) (by decide))
                            (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 51] record.equityTradeVenue (by decide) (by decide))
                             (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 52] record.equityBuyClearingFirm (by decide) (by decide))
                              (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 53] record.equitySellClearingFirm (by decide) (by decide))
                               (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 54] record.equityExDestination (by decide) (by decide))
                                (paired_cons pairing _ _ (paired_required pairing [50, 50, 48, 50, 54] record.crossInitiator (by decide) (by decide))
                                 (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 56] record.crossOnBehalfOfID (by decide) (by decide))
                                  (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 54, 48] record.equityTransactTime (by decide) (by decide))
                                   (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 49] record.terminalOperatorId (by decide) (by decide))
                                    (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 50] record.additionalClientInfo (by decide) (by decide))
                                     (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 53] record.referencePrice (by decide) (by decide))
                                      (paired_none pairing))))))))))))))))))))))))))))))))))))

structure NewOrderMultileg where
  possResend : Option (Terminated 1)  -- tag 97
  account : Option (Terminated 1)  -- tag 1
  clearingOptionalData : Option (Terminated 1)  -- tag 9324
  clOrdId : Terminated 1  -- tag 11
  transactTime : Terminated 1  -- tag 60
  securityType : Terminated 1  -- tag 167
  side : Terminated 1  -- tag 54
  symbol : Terminated 1  -- tag 55
  noLegs : List NoLegs  -- tag 555
  routingFirmID : Option (Terminated 1)  -- tag 7933
  execInst : Option (Terminated 1)  -- tag 18
  orderQty : Terminated 1  -- tag 38
  maxFloor : Option (Terminated 1)  -- tag 111
  displayRange : Option (Terminated 1)  -- tag 8020
  ordType : Terminated 1  -- tag 40
  price : Terminated 1  -- tag 44
  clearingFirm : Option (Terminated 1)  -- tag 439
  clearingAccount : Option (Terminated 1)  -- tag 440
  drillThruProtection : Option (Terminated 1)  -- tag 6253
  routingInst : Option (Terminated 1)  -- tag 9303
  attributedQuote : Option (Terminated 1)  -- tag 9732
  clientID : Option (Terminated 1)  -- tag 109
  targetPartyID : Option (Terminated 1)  -- tag 1462
  auctionID : Option (Terminated 1)  -- tag 9370
  rule80A : Option (Terminated 1)  -- tag 47
  timeInForce : Option (Terminated 1)  -- tag 59
  sessionEligibility : Option (Terminated 1)  -- tag 22017
  expireTime : Option (Terminated 1)  -- tag 126
  preventMatch : Option (Terminated 1)  -- tag 7928
  riskReset : Option (Terminated 1)  -- tag 7692
  customGroupID : Option (Terminated 1)  -- tag 7699
  priceType : Option (Terminated 1)  -- tag 423
  orderOrigin : Option (Terminated 1)  -- tag 9465
  held : Option (Terminated 1)  -- tag 20012
  fLEXAuctionDuration : Option (Terminated 1)  -- tag 21010
  fLEXHedgeExecInst : Option (Terminated 1)  -- tag 21005
  fLEXPreFacilPrice : Option (Terminated 1)  -- tag 21008
  frequentTraderID : Option (Terminated 1)  -- tag 21097
  floorRoutingInst : Option (Terminated 1)  -- tag 22303
  strategyID : Option (Terminated 1)  -- tag 22002
  oRS : Option (Terminated 1)  -- tag 22003
  comboOrder : Option (Terminated 1)  -- tag 22005
  compression : Option (Terminated 1)  -- tag 22006
  tiedHedge : Option (Terminated 1)  -- tag 22018
  equityPartyID : Option (Terminated 1)  -- tag 22008
  equityExDestination : Option (Terminated 1)  -- tag 22016
  crossInitiator : Terminated 1  -- tag 22026
  crossOnBehalfOfID : Option (Terminated 1)  -- tag 22028
  equityLegShortSell : Option (Terminated 1)  -- tag 22624
  floorDestination : Option (Terminated 1)  -- tag 22100
  terminalOperatorId : Option (Terminated 1)  -- tag 22021
  additionalClientInfo : Option (Terminated 1)  -- tag 22022
  referencePrice : Option (Terminated 1)  -- tag 22025
  oEOID : Option (Terminated 1)  -- tag 25004
  cTICode : Option (Terminated 1)  -- tag 9702
  manualOrderIndicator : Option (Terminated 1)  -- tag 1028
  stopPx : Option (Terminated 1)  -- tag 99
  futuresSenderLocationID : Option (Terminated 1)  -- tag 25030
  futuresAccount : Option (Terminated 1)  -- tag 25027
  futuresEFID : Option (Terminated 1)  -- tag 25028
  stopPxType : Option (Terminated 1)  -- tag 25026
  futuresCapacity : Option (Terminated 1)  -- tag 25029

def NewOrderMultileg.parts (record : NewOrderMultileg) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.optional [49] record.account,
   Part.optional [57, 51, 50, 52] record.clearingOptionalData,
   Part.required [49, 49] record.clOrdId,
   Part.required [54, 48] record.transactTime,
   Part.required [49, 54, 55] record.securityType,
   Part.required [53, 52] record.side,
   Part.required [53, 53] record.symbol,
   Part.group [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within record.noLegs,
   Part.optional [55, 57, 51, 51] record.routingFirmID,
   Part.optional [49, 56] record.execInst,
   Part.required [51, 56] record.orderQty,
   Part.optional [49, 49, 49] record.maxFloor,
   Part.optional [56, 48, 50, 48] record.displayRange,
   Part.required [52, 48] record.ordType,
   Part.required [52, 52] record.price,
   Part.optional [52, 51, 57] record.clearingFirm,
   Part.optional [52, 52, 48] record.clearingAccount,
   Part.optional [54, 50, 53, 51] record.drillThruProtection,
   Part.optional [57, 51, 48, 51] record.routingInst,
   Part.optional [57, 55, 51, 50] record.attributedQuote,
   Part.optional [49, 48, 57] record.clientID,
   Part.optional [49, 52, 54, 50] record.targetPartyID,
   Part.optional [57, 51, 55, 48] record.auctionID,
   Part.optional [52, 55] record.rule80A,
   Part.optional [53, 57] record.timeInForce,
   Part.optional [50, 50, 48, 49, 55] record.sessionEligibility,
   Part.optional [49, 50, 54] record.expireTime,
   Part.optional [55, 57, 50, 56] record.preventMatch,
   Part.optional [55, 54, 57, 50] record.riskReset,
   Part.optional [55, 54, 57, 57] record.customGroupID,
   Part.optional [52, 50, 51] record.priceType,
   Part.optional [57, 52, 54, 53] record.orderOrigin,
   Part.optional [50, 48, 48, 49, 50] record.held,
   Part.optional [50, 49, 48, 49, 48] record.fLEXAuctionDuration,
   Part.optional [50, 49, 48, 48, 53] record.fLEXHedgeExecInst,
   Part.optional [50, 49, 48, 48, 56] record.fLEXPreFacilPrice,
   Part.optional [50, 49, 48, 57, 55] record.frequentTraderID,
   Part.optional [50, 50, 51, 48, 51] record.floorRoutingInst,
   Part.optional [50, 50, 48, 48, 50] record.strategyID,
   Part.optional [50, 50, 48, 48, 51] record.oRS,
   Part.optional [50, 50, 48, 48, 53] record.comboOrder,
   Part.optional [50, 50, 48, 48, 54] record.compression,
   Part.optional [50, 50, 48, 49, 56] record.tiedHedge,
   Part.optional [50, 50, 48, 48, 56] record.equityPartyID,
   Part.optional [50, 50, 48, 49, 54] record.equityExDestination,
   Part.required [50, 50, 48, 50, 54] record.crossInitiator,
   Part.optional [50, 50, 48, 50, 56] record.crossOnBehalfOfID,
   Part.optional [50, 50, 54, 50, 52] record.equityLegShortSell,
   Part.optional [50, 50, 49, 48, 48] record.floorDestination,
   Part.optional [50, 50, 48, 50, 49] record.terminalOperatorId,
   Part.optional [50, 50, 48, 50, 50] record.additionalClientInfo,
   Part.optional [50, 50, 48, 50, 53] record.referencePrice,
   Part.optional [50, 53, 48, 48, 52] record.oEOID,
   Part.optional [57, 55, 48, 50] record.cTICode,
   Part.optional [49, 48, 50, 56] record.manualOrderIndicator,
   Part.optional [57, 57] record.stopPx,
   Part.optional [50, 53, 48, 51, 48] record.futuresSenderLocationID,
   Part.optional [50, 53, 48, 50, 55] record.futuresAccount,
   Part.optional [50, 53, 48, 50, 56] record.futuresEFID,
   Part.optional [50, 53, 48, 50, 54] record.stopPxType,
   Part.optional [50, 53, 48, 50, 57] record.futuresCapacity]

def NewOrderMultileg.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[49]], [[57, 51, 50, 52]], [[49, 49]], [[54, 48]], [[49, 54, 55]], [[53, 52]], [[53, 53]], [53, 53, 53] :: NoLegs.members, [[55, 57, 51, 51]], [[49, 56]], [[51, 56]], [[49, 49, 49]], [[56, 48, 50, 48]], [[52, 48]], [[52, 52]], [[52, 51, 57]], [[52, 52, 48]], [[54, 50, 53, 51]], [[57, 51, 48, 51]], [[57, 55, 51, 50]], [[49, 48, 57]], [[49, 52, 54, 50]], [[57, 51, 55, 48]], [[52, 55]], [[53, 57]], [[50, 50, 48, 49, 55]], [[49, 50, 54]], [[55, 57, 50, 56]], [[55, 54, 57, 50]], [[55, 54, 57, 57]], [[52, 50, 51]], [[57, 52, 54, 53]], [[50, 48, 48, 49, 50]], [[50, 49, 48, 49, 48]], [[50, 49, 48, 48, 53]], [[50, 49, 48, 48, 56]], [[50, 49, 48, 57, 55]], [[50, 50, 51, 48, 51]], [[50, 50, 48, 48, 50]], [[50, 50, 48, 48, 51]], [[50, 50, 48, 48, 53]], [[50, 50, 48, 48, 54]], [[50, 50, 48, 49, 56]], [[50, 50, 48, 48, 56]], [[50, 50, 48, 49, 54]], [[50, 50, 48, 50, 54]], [[50, 50, 48, 50, 56]], [[50, 50, 54, 50, 52]], [[50, 50, 49, 48, 48]], [[50, 50, 48, 50, 49]], [[50, 50, 48, 50, 50]], [[50, 50, 48, 50, 53]], [[50, 53, 48, 48, 52]], [[57, 55, 48, 50]], [[49, 48, 50, 56]], [[57, 57]], [[50, 53, 48, 51, 48]], [[50, 53, 48, 50, 55]], [[50, 53, 48, 50, 56]], [[50, 53, 48, 50, 54]], [[50, 53, 48, 50, 57]]]

theorem NewOrderMultileg.shape (record : NewOrderMultileg) : record.parts.map Part.tags = NewOrderMultileg.tags := rfl

def NewOrderMultileg.decode (tokens : List Token) : Option NewOrderMultileg := do
  let possResend ← readOptional [57, 55] tokens
  let account ← readOptional [49] tokens
  let clearingOptionalData ← readOptional [57, 51, 50, 52] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let transactTime ← readRequired [54, 48] tokens
  let securityType ← readRequired [49, 54, 55] tokens
  let side ← readRequired [53, 52] tokens
  let symbol ← readRequired [53, 53] tokens
  let noLegs ← readGroup [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.decode tokens
  let routingFirmID ← readOptional [55, 57, 51, 51] tokens
  let execInst ← readOptional [49, 56] tokens
  let orderQty ← readRequired [51, 56] tokens
  let maxFloor ← readOptional [49, 49, 49] tokens
  let displayRange ← readOptional [56, 48, 50, 48] tokens
  let ordType ← readRequired [52, 48] tokens
  let price ← readRequired [52, 52] tokens
  let clearingFirm ← readOptional [52, 51, 57] tokens
  let clearingAccount ← readOptional [52, 52, 48] tokens
  let drillThruProtection ← readOptional [54, 50, 53, 51] tokens
  let routingInst ← readOptional [57, 51, 48, 51] tokens
  let attributedQuote ← readOptional [57, 55, 51, 50] tokens
  let clientID ← readOptional [49, 48, 57] tokens
  let targetPartyID ← readOptional [49, 52, 54, 50] tokens
  let auctionID ← readOptional [57, 51, 55, 48] tokens
  let rule80A ← readOptional [52, 55] tokens
  let timeInForce ← readOptional [53, 57] tokens
  let sessionEligibility ← readOptional [50, 50, 48, 49, 55] tokens
  let expireTime ← readOptional [49, 50, 54] tokens
  let preventMatch ← readOptional [55, 57, 50, 56] tokens
  let riskReset ← readOptional [55, 54, 57, 50] tokens
  let customGroupID ← readOptional [55, 54, 57, 57] tokens
  let priceType ← readOptional [52, 50, 51] tokens
  let orderOrigin ← readOptional [57, 52, 54, 53] tokens
  let held ← readOptional [50, 48, 48, 49, 50] tokens
  let fLEXAuctionDuration ← readOptional [50, 49, 48, 49, 48] tokens
  let fLEXHedgeExecInst ← readOptional [50, 49, 48, 48, 53] tokens
  let fLEXPreFacilPrice ← readOptional [50, 49, 48, 48, 56] tokens
  let frequentTraderID ← readOptional [50, 49, 48, 57, 55] tokens
  let floorRoutingInst ← readOptional [50, 50, 51, 48, 51] tokens
  let strategyID ← readOptional [50, 50, 48, 48, 50] tokens
  let oRS ← readOptional [50, 50, 48, 48, 51] tokens
  let comboOrder ← readOptional [50, 50, 48, 48, 53] tokens
  let compression ← readOptional [50, 50, 48, 48, 54] tokens
  let tiedHedge ← readOptional [50, 50, 48, 49, 56] tokens
  let equityPartyID ← readOptional [50, 50, 48, 48, 56] tokens
  let equityExDestination ← readOptional [50, 50, 48, 49, 54] tokens
  let crossInitiator ← readRequired [50, 50, 48, 50, 54] tokens
  let crossOnBehalfOfID ← readOptional [50, 50, 48, 50, 56] tokens
  let equityLegShortSell ← readOptional [50, 50, 54, 50, 52] tokens
  let floorDestination ← readOptional [50, 50, 49, 48, 48] tokens
  let terminalOperatorId ← readOptional [50, 50, 48, 50, 49] tokens
  let additionalClientInfo ← readOptional [50, 50, 48, 50, 50] tokens
  let referencePrice ← readOptional [50, 50, 48, 50, 53] tokens
  let oEOID ← readOptional [50, 53, 48, 48, 52] tokens
  let cTICode ← readOptional [57, 55, 48, 50] tokens
  let manualOrderIndicator ← readOptional [49, 48, 50, 56] tokens
  let stopPx ← readOptional [57, 57] tokens
  let futuresSenderLocationID ← readOptional [50, 53, 48, 51, 48] tokens
  let futuresAccount ← readOptional [50, 53, 48, 50, 55] tokens
  let futuresEFID ← readOptional [50, 53, 48, 50, 56] tokens
  let stopPxType ← readOptional [50, 53, 48, 50, 54] tokens
  let futuresCapacity ← readOptional [50, 53, 48, 50, 57] tokens
  pure { possResend, account, clearingOptionalData, clOrdId, transactTime, securityType, side, symbol, noLegs, routingFirmID, execInst, orderQty, maxFloor, displayRange, ordType, price, clearingFirm, clearingAccount, drillThruProtection, routingInst, attributedQuote, clientID, targetPartyID, auctionID, rule80A, timeInForce, sessionEligibility, expireTime, preventMatch, riskReset, customGroupID, priceType, orderOrigin, held, fLEXAuctionDuration, fLEXHedgeExecInst, fLEXPreFacilPrice, frequentTraderID, floorRoutingInst, strategyID, oRS, comboOrder, compression, tiedHedge, equityPartyID, equityExDestination, crossInitiator, crossOnBehalfOfID, equityLegShortSell, floorDestination, terminalOperatorId, additionalClientInfo, referencePrice, oEOID, cTICode, manualOrderIndicator, stopPx, futuresSenderLocationID, futuresAccount, futuresEFID, stopPxType, futuresCapacity }

theorem NewOrderMultileg.decode_agrees (record : NewOrderMultileg) (tokens : List Token)
    (agrees : ∀ tags ∈ NewOrderMultileg.tags, select tags tokens = select tags (encodeParts record.parts)) :
    NewOrderMultileg.decode tokens = some record := by
  have distinct : NewOrderMultileg.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have clearingOptionalData := readOptional_part [57, 51, 50, 52] record.clearingOptionalData tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have securityType := readRequired_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have noLegs := readGroup_part [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.encode NoLegs.within NoLegs.decode NoLegs.decode_encode NoLegs.led record.noLegs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have routingFirmID := readOptional_part [55, 57, 51, 51] record.routingFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have execInst := readOptional_part [49, 56] record.execInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have orderQty := readRequired_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have maxFloor := readOptional_part [49, 49, 49] record.maxFloor tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have displayRange := readOptional_part [56, 48, 50, 48] record.displayRange tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have ordType := readRequired_part [52, 48] record.ordType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have price := readRequired_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have clearingFirm := readOptional_part [52, 51, 57] record.clearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have clearingAccount := readOptional_part [52, 52, 48] record.clearingAccount tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have drillThruProtection := readOptional_part [54, 50, 53, 51] record.drillThruProtection tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have routingInst := readOptional_part [57, 51, 48, 51] record.routingInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have attributedQuote := readOptional_part [57, 55, 51, 50] record.attributedQuote tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have clientID := readOptional_part [49, 48, 57] record.clientID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have targetPartyID := readOptional_part [49, 52, 54, 50] record.targetPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  have auctionID := readOptional_part [57, 51, 55, 48] record.auctionID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 23 (by decide +kernel)))
  have rule80A := readOptional_part [52, 55] record.rule80A tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 24 (by decide +kernel)))
  have timeInForce := readOptional_part [53, 57] record.timeInForce tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 25 (by decide +kernel)))
  have sessionEligibility := readOptional_part [50, 50, 48, 49, 55] record.sessionEligibility tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 26 (by decide +kernel)))
  have expireTime := readOptional_part [49, 50, 54] record.expireTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 27 (by decide +kernel)))
  have preventMatch := readOptional_part [55, 57, 50, 56] record.preventMatch tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 28 (by decide +kernel)))
  have riskReset := readOptional_part [55, 54, 57, 50] record.riskReset tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 29 (by decide +kernel)))
  have customGroupID := readOptional_part [55, 54, 57, 57] record.customGroupID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 30 (by decide +kernel)))
  have priceType := readOptional_part [52, 50, 51] record.priceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 31 (by decide +kernel)))
  have orderOrigin := readOptional_part [57, 52, 54, 53] record.orderOrigin tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 32 (by decide +kernel)))
  have held := readOptional_part [50, 48, 48, 49, 50] record.held tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 33 (by decide +kernel)))
  have fLEXAuctionDuration := readOptional_part [50, 49, 48, 49, 48] record.fLEXAuctionDuration tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 34 (by decide +kernel)))
  have fLEXHedgeExecInst := readOptional_part [50, 49, 48, 48, 53] record.fLEXHedgeExecInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 35 (by decide +kernel)))
  have fLEXPreFacilPrice := readOptional_part [50, 49, 48, 48, 56] record.fLEXPreFacilPrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 36 (by decide +kernel)))
  have frequentTraderID := readOptional_part [50, 49, 48, 57, 55] record.frequentTraderID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 37 (by decide +kernel)))
  have floorRoutingInst := readOptional_part [50, 50, 51, 48, 51] record.floorRoutingInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 38 (by decide +kernel)))
  have strategyID := readOptional_part [50, 50, 48, 48, 50] record.strategyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 39 (by decide +kernel)))
  have oRS := readOptional_part [50, 50, 48, 48, 51] record.oRS tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 40 (by decide +kernel)))
  have comboOrder := readOptional_part [50, 50, 48, 48, 53] record.comboOrder tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 41 (by decide +kernel)))
  have compression := readOptional_part [50, 50, 48, 48, 54] record.compression tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 42 (by decide +kernel)))
  have tiedHedge := readOptional_part [50, 50, 48, 49, 56] record.tiedHedge tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 43 (by decide +kernel)))
  have equityPartyID := readOptional_part [50, 50, 48, 48, 56] record.equityPartyID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 44 (by decide +kernel)))
  have equityExDestination := readOptional_part [50, 50, 48, 49, 54] record.equityExDestination tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 45 (by decide +kernel)))
  have crossInitiator := readRequired_part [50, 50, 48, 50, 54] record.crossInitiator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 46 (by decide +kernel)))
  have crossOnBehalfOfID := readOptional_part [50, 50, 48, 50, 56] record.crossOnBehalfOfID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 47 (by decide +kernel)))
  have equityLegShortSell := readOptional_part [50, 50, 54, 50, 52] record.equityLegShortSell tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 48 (by decide +kernel)))
  have floorDestination := readOptional_part [50, 50, 49, 48, 48] record.floorDestination tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 49 (by decide +kernel)))
  have terminalOperatorId := readOptional_part [50, 50, 48, 50, 49] record.terminalOperatorId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 50 (by decide +kernel)))
  have additionalClientInfo := readOptional_part [50, 50, 48, 50, 50] record.additionalClientInfo tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 51 (by decide +kernel)))
  have referencePrice := readOptional_part [50, 50, 48, 50, 53] record.referencePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 52 (by decide +kernel)))
  have oEOID := readOptional_part [50, 53, 48, 48, 52] record.oEOID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 53 (by decide +kernel)))
  have cTICode := readOptional_part [57, 55, 48, 50] record.cTICode tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 54 (by decide +kernel)))
  have manualOrderIndicator := readOptional_part [49, 48, 50, 56] record.manualOrderIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 55 (by decide +kernel)))
  have stopPx := readOptional_part [57, 57] record.stopPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 56 (by decide +kernel)))
  have futuresSenderLocationID := readOptional_part [50, 53, 48, 51, 48] record.futuresSenderLocationID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 57 (by decide +kernel)))
  have futuresAccount := readOptional_part [50, 53, 48, 50, 55] record.futuresAccount tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 58 (by decide +kernel)))
  have futuresEFID := readOptional_part [50, 53, 48, 50, 56] record.futuresEFID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 59 (by decide +kernel)))
  have stopPxType := readOptional_part [50, 53, 48, 50, 54] record.stopPxType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 60 (by decide +kernel)))
  have futuresCapacity := readOptional_part [50, 53, 48, 50, 57] record.futuresCapacity tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 61 (by decide +kernel)))
  simp only [NewOrderMultileg.decode, possResend, account, clearingOptionalData, clOrdId, transactTime, securityType, side, symbol, noLegs, routingFirmID, execInst, orderQty, maxFloor, displayRange, ordType, price, clearingFirm, clearingAccount, drillThruProtection, routingInst, attributedQuote, clientID, targetPartyID, auctionID, rule80A, timeInForce, sessionEligibility, expireTime, preventMatch, riskReset, customGroupID, priceType, orderOrigin, held, fLEXAuctionDuration, fLEXHedgeExecInst, fLEXPreFacilPrice, frequentTraderID, floorRoutingInst, strategyID, oRS, comboOrder, compression, tiedHedge, equityPartyID, equityExDestination, crossInitiator, crossOnBehalfOfID, equityLegShortSell, floorDestination, terminalOperatorId, additionalClientInfo, referencePrice, oEOID, cTICode, manualOrderIndicator, stopPx, futuresSenderLocationID, futuresAccount, futuresEFID, stopPxType, futuresCapacity, some_bind] <;> rfl

theorem NewOrderMultileg.taken (record : NewOrderMultileg) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [57, 51, 50, 52] record.clearingOptionalData (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [49, 54, 55] record.securityType (by decide) (by decide))
        (paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
          (paired_cons pairing _ _ (paired_group pairing [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within (by decide) (by decide) NoLegs.taken record.noLegs)
           (paired_cons pairing _ _ (paired_optional pairing [55, 57, 51, 51] record.routingFirmID (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49, 56] record.execInst (by decide) (by decide))
             (paired_cons pairing _ _ (paired_required pairing [51, 56] record.orderQty (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [49, 49, 49] record.maxFloor (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [56, 48, 50, 48] record.displayRange (by decide) (by decide))
                (paired_cons pairing _ _ (paired_required pairing [52, 48] record.ordType (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_required pairing [52, 52] record.price (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [52, 51, 57] record.clearingFirm (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [52, 52, 48] record.clearingAccount (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [54, 50, 53, 51] record.drillThruProtection (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [57, 51, 48, 51] record.routingInst (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [57, 55, 51, 50] record.attributedQuote (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_optional pairing [49, 48, 57] record.clientID (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_optional pairing [49, 52, 54, 50] record.targetPartyID (by decide) (by decide))
                         (paired_cons pairing _ _ (paired_optional pairing [57, 51, 55, 48] record.auctionID (by decide) (by decide))
                          (paired_cons pairing _ _ (paired_optional pairing [52, 55] record.rule80A (by decide) (by decide))
                           (paired_cons pairing _ _ (paired_optional pairing [53, 57] record.timeInForce (by decide) (by decide))
                            (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 55] record.sessionEligibility (by decide) (by decide))
                             (paired_cons pairing _ _ (paired_optional pairing [49, 50, 54] record.expireTime (by decide) (by decide))
                              (paired_cons pairing _ _ (paired_optional pairing [55, 57, 50, 56] record.preventMatch (by decide) (by decide))
                               (paired_cons pairing _ _ (paired_optional pairing [55, 54, 57, 50] record.riskReset (by decide) (by decide))
                                (paired_cons pairing _ _ (paired_optional pairing [55, 54, 57, 57] record.customGroupID (by decide) (by decide))
                                 (paired_cons pairing _ _ (paired_optional pairing [52, 50, 51] record.priceType (by decide) (by decide))
                                  (paired_cons pairing _ _ (paired_optional pairing [57, 52, 54, 53] record.orderOrigin (by decide) (by decide))
                                   (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48, 49, 50] record.held (by decide) (by decide))
                                    (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 49, 48] record.fLEXAuctionDuration (by decide) (by decide))
                                     (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 48, 53] record.fLEXHedgeExecInst (by decide) (by decide))
                                      (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 48, 56] record.fLEXPreFacilPrice (by decide) (by decide))
                                       (paired_cons pairing _ _ (paired_optional pairing [50, 49, 48, 57, 55] record.frequentTraderID (by decide) (by decide))
                                        (paired_cons pairing _ _ (paired_optional pairing [50, 50, 51, 48, 51] record.floorRoutingInst (by decide) (by decide))
                                         (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 50] record.strategyID (by decide) (by decide))
                                          (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 51] record.oRS (by decide) (by decide))
                                           (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 53] record.comboOrder (by decide) (by decide))
                                            (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 54] record.compression (by decide) (by decide))
                                             (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 56] record.tiedHedge (by decide) (by decide))
                                              (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 56] record.equityPartyID (by decide) (by decide))
                                               (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 49, 54] record.equityExDestination (by decide) (by decide))
                                                (paired_cons pairing _ _ (paired_required pairing [50, 50, 48, 50, 54] record.crossInitiator (by decide) (by decide))
                                                 (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 56] record.crossOnBehalfOfID (by decide) (by decide))
                                                  (paired_cons pairing _ _ (paired_optional pairing [50, 50, 54, 50, 52] record.equityLegShortSell (by decide) (by decide))
                                                   (paired_cons pairing _ _ (paired_optional pairing [50, 50, 49, 48, 48] record.floorDestination (by decide) (by decide))
                                                    (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 49] record.terminalOperatorId (by decide) (by decide))
                                                     (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 50] record.additionalClientInfo (by decide) (by decide))
                                                      (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 50, 53] record.referencePrice (by decide) (by decide))
                                                       (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 48, 52] record.oEOID (by decide) (by decide))
                                                        (paired_cons pairing _ _ (paired_optional pairing [57, 55, 48, 50] record.cTICode (by decide) (by decide))
                                                         (paired_cons pairing _ _ (paired_optional pairing [49, 48, 50, 56] record.manualOrderIndicator (by decide) (by decide))
                                                          (paired_cons pairing _ _ (paired_optional pairing [57, 57] record.stopPx (by decide) (by decide))
                                                           (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 51, 48] record.futuresSenderLocationID (by decide) (by decide))
                                                            (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 50, 55] record.futuresAccount (by decide) (by decide))
                                                             (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 50, 56] record.futuresEFID (by decide) (by decide))
                                                              (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 50, 54] record.stopPxType (by decide) (by decide))
                                                               (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 50, 57] record.futuresCapacity (by decide) (by decide))
                                                                (paired_none pairing))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure SecurityDefinitionRequest where
  possResend : Option (Terminated 1)  -- tag 97
  clOrdId : Terminated 1  -- tag 11
  transactTime : Terminated 1  -- tag 60
  securityType : Terminated 1  -- tag 167
  priceType : Option (Terminated 1)  -- tag 423
  noLegs : List NoLegs  -- tag 555

def SecurityDefinitionRequest.parts (record : SecurityDefinitionRequest) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.required [49, 49] record.clOrdId,
   Part.required [54, 48] record.transactTime,
   Part.required [49, 54, 55] record.securityType,
   Part.optional [52, 50, 51] record.priceType,
   Part.group [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within record.noLegs]

def SecurityDefinitionRequest.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[49, 49]], [[54, 48]], [[49, 54, 55]], [[52, 50, 51]], [53, 53, 53] :: NoLegs.members]

theorem SecurityDefinitionRequest.shape (record : SecurityDefinitionRequest) : record.parts.map Part.tags = SecurityDefinitionRequest.tags := rfl

def SecurityDefinitionRequest.decode (tokens : List Token) : Option SecurityDefinitionRequest := do
  let possResend ← readOptional [57, 55] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let transactTime ← readRequired [54, 48] tokens
  let securityType ← readRequired [49, 54, 55] tokens
  let priceType ← readOptional [52, 50, 51] tokens
  let noLegs ← readGroup [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.decode tokens
  pure { possResend, clOrdId, transactTime, securityType, priceType, noLegs }

theorem SecurityDefinitionRequest.decode_agrees (record : SecurityDefinitionRequest) (tokens : List Token)
    (agrees : ∀ tags ∈ SecurityDefinitionRequest.tags, select tags tokens = select tags (encodeParts record.parts)) :
    SecurityDefinitionRequest.decode tokens = some record := by
  have distinct : SecurityDefinitionRequest.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have securityType := readRequired_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have priceType := readOptional_part [52, 50, 51] record.priceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have noLegs := readGroup_part [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.encode NoLegs.within NoLegs.decode NoLegs.decode_encode NoLegs.led record.noLegs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  simp only [SecurityDefinitionRequest.decode, possResend, clOrdId, transactTime, securityType, priceType, noLegs, some_bind] <;> rfl

theorem SecurityDefinitionRequest.taken (record : SecurityDefinitionRequest) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [49, 54, 55] record.securityType (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [52, 50, 51] record.priceType (by decide) (by decide))
       (paired_cons pairing _ _ (paired_group pairing [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within (by decide) (by decide) NoLegs.taken record.noLegs)
        (paired_none pairing))))))

structure OrderCancelRequest where
  possResend : Option (Terminated 1)  -- tag 97
  clOrdId : Terminated 1  -- tag 11
  origClOrdID : Terminated 1  -- tag 41
  orderId : Option (Terminated 1)  -- tag 37
  transactTime : Terminated 1  -- tag 60
  symbol : Option (Terminated 1)  -- tag 55
  openClose : Option (Terminated 1)  -- tag 77
  maturityMonth : Option (Terminated 1)  -- tag 200
  maturityDay : Option (Terminated 1)  -- tag 205
  putOrCall : Option (Terminated 1)  -- tag 201
  strikePrice : Option (Terminated 1)  -- tag 202
  side : Option (Terminated 1)  -- tag 54
  orderQty : Option (Terminated 1)  -- tag 38
  massCancelInst : Option (Terminated 1)  -- tag 7700
  massCancelID : Option (Terminated 1)  -- tag 7695
  routingFirmID : Option (Terminated 1)  -- tag 7933

def OrderCancelRequest.parts (record : OrderCancelRequest) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.required [49, 49] record.clOrdId,
   Part.required [52, 49] record.origClOrdID,
   Part.optional [51, 55] record.orderId,
   Part.required [54, 48] record.transactTime,
   Part.optional [53, 53] record.symbol,
   Part.optional [55, 55] record.openClose,
   Part.optional [50, 48, 48] record.maturityMonth,
   Part.optional [50, 48, 53] record.maturityDay,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.optional [53, 52] record.side,
   Part.optional [51, 56] record.orderQty,
   Part.optional [55, 55, 48, 48] record.massCancelInst,
   Part.optional [55, 54, 57, 53] record.massCancelID,
   Part.optional [55, 57, 51, 51] record.routingFirmID]

def OrderCancelRequest.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[49, 49]], [[52, 49]], [[51, 55]], [[54, 48]], [[53, 53]], [[55, 55]], [[50, 48, 48]], [[50, 48, 53]], [[50, 48, 49]], [[50, 48, 50]], [[53, 52]], [[51, 56]], [[55, 55, 48, 48]], [[55, 54, 57, 53]], [[55, 57, 51, 51]]]

theorem OrderCancelRequest.shape (record : OrderCancelRequest) : record.parts.map Part.tags = OrderCancelRequest.tags := rfl

def OrderCancelRequest.decode (tokens : List Token) : Option OrderCancelRequest := do
  let possResend ← readOptional [57, 55] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let origClOrdID ← readRequired [52, 49] tokens
  let orderId ← readOptional [51, 55] tokens
  let transactTime ← readRequired [54, 48] tokens
  let symbol ← readOptional [53, 53] tokens
  let openClose ← readOptional [55, 55] tokens
  let maturityMonth ← readOptional [50, 48, 48] tokens
  let maturityDay ← readOptional [50, 48, 53] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let side ← readOptional [53, 52] tokens
  let orderQty ← readOptional [51, 56] tokens
  let massCancelInst ← readOptional [55, 55, 48, 48] tokens
  let massCancelID ← readOptional [55, 54, 57, 53] tokens
  let routingFirmID ← readOptional [55, 57, 51, 51] tokens
  pure { possResend, clOrdId, origClOrdID, orderId, transactTime, symbol, openClose, maturityMonth, maturityDay, putOrCall, strikePrice, side, orderQty, massCancelInst, massCancelID, routingFirmID }

theorem OrderCancelRequest.decode_agrees (record : OrderCancelRequest) (tokens : List Token)
    (agrees : ∀ tags ∈ OrderCancelRequest.tags, select tags tokens = select tags (encodeParts record.parts)) :
    OrderCancelRequest.decode tokens = some record := by
  have distinct : OrderCancelRequest.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have origClOrdID := readRequired_part [52, 49] record.origClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have orderId := readOptional_part [51, 55] record.orderId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have symbol := readOptional_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have openClose := readOptional_part [55, 55] record.openClose tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have maturityMonth := readOptional_part [50, 48, 48] record.maturityMonth tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have maturityDay := readOptional_part [50, 48, 53] record.maturityDay tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have side := readOptional_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have orderQty := readOptional_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have massCancelInst := readOptional_part [55, 55, 48, 48] record.massCancelInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have massCancelID := readOptional_part [55, 54, 57, 53] record.massCancelID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have routingFirmID := readOptional_part [55, 57, 51, 51] record.routingFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  simp only [OrderCancelRequest.decode, possResend, clOrdId, origClOrdID, orderId, transactTime, symbol, openClose, maturityMonth, maturityDay, putOrCall, strikePrice, side, orderQty, massCancelInst, massCancelID, routingFirmID, some_bind] <;> rfl

theorem OrderCancelRequest.taken (record : OrderCancelRequest) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [52, 49] record.origClOrdID (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [51, 55] record.orderId (by decide) (by decide))
      (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [53, 53] record.symbol (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [55, 55] record.openClose (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48] record.maturityMonth (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [50, 48, 53] record.maturityDay (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [53, 52] record.side (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [51, 56] record.orderQty (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [55, 55, 48, 48] record.massCancelInst (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [55, 54, 57, 53] record.massCancelID (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [55, 57, 51, 51] record.routingFirmID (by decide) (by decide))
                  (paired_none pairing))))))))))))))))

structure OrderCancelReplaceRequest where
  possResend : Option (Terminated 1)  -- tag 97
  account : Option (Terminated 1)  -- tag 1
  clOrdId : Terminated 1  -- tag 11
  origClOrdID : Terminated 1  -- tag 41
  orderId : Option (Terminated 1)  -- tag 37
  transactTime : Terminated 1  -- tag 60
  symbol : Option (Terminated 1)  -- tag 55
  openClose : Option (Terminated 1)  -- tag 77
  maturityMonth : Option (Terminated 1)  -- tag 200
  maturityDay : Option (Terminated 1)  -- tag 205
  putOrCall : Option (Terminated 1)  -- tag 201
  strikePrice : Option (Terminated 1)  -- tag 202
  side : Option (Terminated 1)  -- tag 54
  orderQty : Terminated 1  -- tag 38
  ordType : Option (Terminated 1)  -- tag 40
  price : Terminated 1  -- tag 44
  execInst : Option (Terminated 1)  -- tag 18
  maxFloor : Option (Terminated 1)  -- tag 111
  stopPx : Option (Terminated 1)  -- tag 99
  cancelOrigOnReject : Option (Terminated 1)  -- tag 9619
  routingFirmID : Option (Terminated 1)  -- tag 7933
  oEOID : Option (Terminated 1)  -- tag 25004
  manualOrderIndicator : Option (Terminated 1)  -- tag 1028

def OrderCancelReplaceRequest.parts (record : OrderCancelReplaceRequest) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.optional [49] record.account,
   Part.required [49, 49] record.clOrdId,
   Part.required [52, 49] record.origClOrdID,
   Part.optional [51, 55] record.orderId,
   Part.required [54, 48] record.transactTime,
   Part.optional [53, 53] record.symbol,
   Part.optional [55, 55] record.openClose,
   Part.optional [50, 48, 48] record.maturityMonth,
   Part.optional [50, 48, 53] record.maturityDay,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.optional [53, 52] record.side,
   Part.required [51, 56] record.orderQty,
   Part.optional [52, 48] record.ordType,
   Part.required [52, 52] record.price,
   Part.optional [49, 56] record.execInst,
   Part.optional [49, 49, 49] record.maxFloor,
   Part.optional [57, 57] record.stopPx,
   Part.optional [57, 54, 49, 57] record.cancelOrigOnReject,
   Part.optional [55, 57, 51, 51] record.routingFirmID,
   Part.optional [50, 53, 48, 48, 52] record.oEOID,
   Part.optional [49, 48, 50, 56] record.manualOrderIndicator]

def OrderCancelReplaceRequest.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[49]], [[49, 49]], [[52, 49]], [[51, 55]], [[54, 48]], [[53, 53]], [[55, 55]], [[50, 48, 48]], [[50, 48, 53]], [[50, 48, 49]], [[50, 48, 50]], [[53, 52]], [[51, 56]], [[52, 48]], [[52, 52]], [[49, 56]], [[49, 49, 49]], [[57, 57]], [[57, 54, 49, 57]], [[55, 57, 51, 51]], [[50, 53, 48, 48, 52]], [[49, 48, 50, 56]]]

theorem OrderCancelReplaceRequest.shape (record : OrderCancelReplaceRequest) : record.parts.map Part.tags = OrderCancelReplaceRequest.tags := rfl

def OrderCancelReplaceRequest.decode (tokens : List Token) : Option OrderCancelReplaceRequest := do
  let possResend ← readOptional [57, 55] tokens
  let account ← readOptional [49] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let origClOrdID ← readRequired [52, 49] tokens
  let orderId ← readOptional [51, 55] tokens
  let transactTime ← readRequired [54, 48] tokens
  let symbol ← readOptional [53, 53] tokens
  let openClose ← readOptional [55, 55] tokens
  let maturityMonth ← readOptional [50, 48, 48] tokens
  let maturityDay ← readOptional [50, 48, 53] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let side ← readOptional [53, 52] tokens
  let orderQty ← readRequired [51, 56] tokens
  let ordType ← readOptional [52, 48] tokens
  let price ← readRequired [52, 52] tokens
  let execInst ← readOptional [49, 56] tokens
  let maxFloor ← readOptional [49, 49, 49] tokens
  let stopPx ← readOptional [57, 57] tokens
  let cancelOrigOnReject ← readOptional [57, 54, 49, 57] tokens
  let routingFirmID ← readOptional [55, 57, 51, 51] tokens
  let oEOID ← readOptional [50, 53, 48, 48, 52] tokens
  let manualOrderIndicator ← readOptional [49, 48, 50, 56] tokens
  pure { possResend, account, clOrdId, origClOrdID, orderId, transactTime, symbol, openClose, maturityMonth, maturityDay, putOrCall, strikePrice, side, orderQty, ordType, price, execInst, maxFloor, stopPx, cancelOrigOnReject, routingFirmID, oEOID, manualOrderIndicator }

theorem OrderCancelReplaceRequest.decode_agrees (record : OrderCancelReplaceRequest) (tokens : List Token)
    (agrees : ∀ tags ∈ OrderCancelReplaceRequest.tags, select tags tokens = select tags (encodeParts record.parts)) :
    OrderCancelReplaceRequest.decode tokens = some record := by
  have distinct : OrderCancelReplaceRequest.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have origClOrdID := readRequired_part [52, 49] record.origClOrdID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have orderId := readOptional_part [51, 55] record.orderId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have symbol := readOptional_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have openClose := readOptional_part [55, 55] record.openClose tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have maturityMonth := readOptional_part [50, 48, 48] record.maturityMonth tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have maturityDay := readOptional_part [50, 48, 53] record.maturityDay tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have side := readOptional_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have orderQty := readRequired_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have ordType := readOptional_part [52, 48] record.ordType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have price := readRequired_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have execInst := readOptional_part [49, 56] record.execInst tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have maxFloor := readOptional_part [49, 49, 49] record.maxFloor tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have stopPx := readOptional_part [57, 57] record.stopPx tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have cancelOrigOnReject := readOptional_part [57, 54, 49, 57] record.cancelOrigOnReject tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have routingFirmID := readOptional_part [55, 57, 51, 51] record.routingFirmID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have oEOID := readOptional_part [50, 53, 48, 48, 52] record.oEOID tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have manualOrderIndicator := readOptional_part [49, 48, 50, 56] record.manualOrderIndicator tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  simp only [OrderCancelReplaceRequest.decode, possResend, account, clOrdId, origClOrdID, orderId, transactTime, symbol, openClose, maturityMonth, maturityDay, putOrCall, strikePrice, side, orderQty, ordType, price, execInst, maxFloor, stopPx, cancelOrigOnReject, routingFirmID, oEOID, manualOrderIndicator, some_bind] <;> rfl

theorem OrderCancelReplaceRequest.taken (record : OrderCancelReplaceRequest) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [52, 49] record.origClOrdID (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [51, 55] record.orderId (by decide) (by decide))
       (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [53, 53] record.symbol (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [55, 55] record.openClose (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48] record.maturityMonth (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [50, 48, 53] record.maturityDay (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
              (paired_cons pairing _ _ (paired_optional pairing [53, 52] record.side (by decide) (by decide))
               (paired_cons pairing _ _ (paired_required pairing [51, 56] record.orderQty (by decide) (by decide))
                (paired_cons pairing _ _ (paired_optional pairing [52, 48] record.ordType (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_required pairing [52, 52] record.price (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_optional pairing [49, 56] record.execInst (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_optional pairing [49, 49, 49] record.maxFloor (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_optional pairing [57, 57] record.stopPx (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_optional pairing [57, 54, 49, 57] record.cancelOrigOnReject (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_optional pairing [55, 57, 51, 51] record.routingFirmID (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_optional pairing [50, 53, 48, 48, 52] record.oEOID (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_optional pairing [49, 48, 50, 56] record.manualOrderIndicator (by decide) (by decide))
                         (paired_none pairing)))))))))))))))))))))))

structure FloorTradeConfirmation where
  clOrdId : Terminated 1  -- tag 11
  execId : Terminated 1  -- tag 17
  symbol : Terminated 1  -- tag 55
  maturityMonth : Option (Terminated 1)  -- tag 200
  maturityDay : Option (Terminated 1)  -- tag 205
  putOrCall : Option (Terminated 1)  -- tag 201
  strikePrice : Option (Terminated 1)  -- tag 202
  transactTime : Terminated 1  -- tag 60
  priceType : Option (Terminated 1)  -- tag 423

def FloorTradeConfirmation.parts (record : FloorTradeConfirmation) : List Part :=
  [Part.required [49, 49] record.clOrdId,
   Part.required [49, 55] record.execId,
   Part.required [53, 53] record.symbol,
   Part.optional [50, 48, 48] record.maturityMonth,
   Part.optional [50, 48, 53] record.maturityDay,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.required [54, 48] record.transactTime,
   Part.optional [52, 50, 51] record.priceType]

def FloorTradeConfirmation.tags : List (List (List UInt8)) :=
  [[[49, 49]], [[49, 55]], [[53, 53]], [[50, 48, 48]], [[50, 48, 53]], [[50, 48, 49]], [[50, 48, 50]], [[54, 48]], [[52, 50, 51]]]

theorem FloorTradeConfirmation.shape (record : FloorTradeConfirmation) : record.parts.map Part.tags = FloorTradeConfirmation.tags := rfl

def FloorTradeConfirmation.decode (tokens : List Token) : Option FloorTradeConfirmation := do
  let clOrdId ← readRequired [49, 49] tokens
  let execId ← readRequired [49, 55] tokens
  let symbol ← readRequired [53, 53] tokens
  let maturityMonth ← readOptional [50, 48, 48] tokens
  let maturityDay ← readOptional [50, 48, 53] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let transactTime ← readRequired [54, 48] tokens
  let priceType ← readOptional [52, 50, 51] tokens
  pure { clOrdId, execId, symbol, maturityMonth, maturityDay, putOrCall, strikePrice, transactTime, priceType }

theorem FloorTradeConfirmation.decode_agrees (record : FloorTradeConfirmation) (tokens : List Token)
    (agrees : ∀ tags ∈ FloorTradeConfirmation.tags, select tags tokens = select tags (encodeParts record.parts)) :
    FloorTradeConfirmation.decode tokens = some record := by
  have distinct : FloorTradeConfirmation.tags.flatten.Nodup := by decide +kernel
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have execId := readRequired_part [49, 55] record.execId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have maturityMonth := readOptional_part [50, 48, 48] record.maturityMonth tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have maturityDay := readOptional_part [50, 48, 53] record.maturityDay tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have priceType := readOptional_part [52, 50, 51] record.priceType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  simp only [FloorTradeConfirmation.decode, clOrdId, execId, symbol, maturityMonth, maturityDay, putOrCall, strikePrice, transactTime, priceType, some_bind] <;> rfl

theorem FloorTradeConfirmation.taken (record : FloorTradeConfirmation) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 55] record.execId (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48] record.maturityMonth (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [50, 48, 53] record.maturityDay (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
         (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [52, 50, 51] record.priceType (by decide) (by decide))
           (paired_none pairing)))))))))

structure AddFloorTrade where
  possResend : Option (Terminated 1)  -- tag 97
  clOrdId : Terminated 1  -- tag 11
  symbol : Terminated 1  -- tag 55
  maturityMonth : Option (Terminated 1)  -- tag 200
  maturityDay : Option (Terminated 1)  -- tag 205
  putOrCall : Option (Terminated 1)  -- tag 201
  strikePrice : Option (Terminated 1)  -- tag 202
  multilegReportingType : Option (Terminated 1)  -- tag 442
  comboOrder : Option (Terminated 1)  -- tag 22005
  execBroker : Option (Terminated 1)  -- tag 76
  account : Option (Terminated 1)  -- tag 1
  clearingOptionalData : Option (Terminated 1)  -- tag 9324
  clearingAccount : Terminated 1  -- tag 440
  clearingFirm : Option (Terminated 1)  -- tag 439
  floorTraderAcr : Terminated 1  -- tag 22049
  contraBroker : Option (Terminated 1)  -- tag 375
  side : Terminated 1  -- tag 54
  orderQty : Terminated 1  -- tag 38
  price : Terminated 1  -- tag 44
  transactTime : Terminated 1  -- tag 60
  openClose : Terminated 1  -- tag 77
  floorTradeTime : Terminated 1  -- tag 5179
  contraTrader : Terminated 1  -- tag 337

def AddFloorTrade.parts (record : AddFloorTrade) : List Part :=
  [Part.optional [57, 55] record.possResend,
   Part.required [49, 49] record.clOrdId,
   Part.required [53, 53] record.symbol,
   Part.optional [50, 48, 48] record.maturityMonth,
   Part.optional [50, 48, 53] record.maturityDay,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.optional [52, 52, 50] record.multilegReportingType,
   Part.optional [50, 50, 48, 48, 53] record.comboOrder,
   Part.optional [55, 54] record.execBroker,
   Part.optional [49] record.account,
   Part.optional [57, 51, 50, 52] record.clearingOptionalData,
   Part.required [52, 52, 48] record.clearingAccount,
   Part.optional [52, 51, 57] record.clearingFirm,
   Part.required [50, 50, 48, 52, 57] record.floorTraderAcr,
   Part.optional [51, 55, 53] record.contraBroker,
   Part.required [53, 52] record.side,
   Part.required [51, 56] record.orderQty,
   Part.required [52, 52] record.price,
   Part.required [54, 48] record.transactTime,
   Part.required [55, 55] record.openClose,
   Part.required [53, 49, 55, 57] record.floorTradeTime,
   Part.required [51, 51, 55] record.contraTrader]

def AddFloorTrade.tags : List (List (List UInt8)) :=
  [[[57, 55]], [[49, 49]], [[53, 53]], [[50, 48, 48]], [[50, 48, 53]], [[50, 48, 49]], [[50, 48, 50]], [[52, 52, 50]], [[50, 50, 48, 48, 53]], [[55, 54]], [[49]], [[57, 51, 50, 52]], [[52, 52, 48]], [[52, 51, 57]], [[50, 50, 48, 52, 57]], [[51, 55, 53]], [[53, 52]], [[51, 56]], [[52, 52]], [[54, 48]], [[55, 55]], [[53, 49, 55, 57]], [[51, 51, 55]]]

theorem AddFloorTrade.shape (record : AddFloorTrade) : record.parts.map Part.tags = AddFloorTrade.tags := rfl

def AddFloorTrade.decode (tokens : List Token) : Option AddFloorTrade := do
  let possResend ← readOptional [57, 55] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let symbol ← readRequired [53, 53] tokens
  let maturityMonth ← readOptional [50, 48, 48] tokens
  let maturityDay ← readOptional [50, 48, 53] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let multilegReportingType ← readOptional [52, 52, 50] tokens
  let comboOrder ← readOptional [50, 50, 48, 48, 53] tokens
  let execBroker ← readOptional [55, 54] tokens
  let account ← readOptional [49] tokens
  let clearingOptionalData ← readOptional [57, 51, 50, 52] tokens
  let clearingAccount ← readRequired [52, 52, 48] tokens
  let clearingFirm ← readOptional [52, 51, 57] tokens
  let floorTraderAcr ← readRequired [50, 50, 48, 52, 57] tokens
  let contraBroker ← readOptional [51, 55, 53] tokens
  let side ← readRequired [53, 52] tokens
  let orderQty ← readRequired [51, 56] tokens
  let price ← readRequired [52, 52] tokens
  let transactTime ← readRequired [54, 48] tokens
  let openClose ← readRequired [55, 55] tokens
  let floorTradeTime ← readRequired [53, 49, 55, 57] tokens
  let contraTrader ← readRequired [51, 51, 55] tokens
  pure { possResend, clOrdId, symbol, maturityMonth, maturityDay, putOrCall, strikePrice, multilegReportingType, comboOrder, execBroker, account, clearingOptionalData, clearingAccount, clearingFirm, floorTraderAcr, contraBroker, side, orderQty, price, transactTime, openClose, floorTradeTime, contraTrader }

theorem AddFloorTrade.decode_agrees (record : AddFloorTrade) (tokens : List Token)
    (agrees : ∀ tags ∈ AddFloorTrade.tags, select tags tokens = select tags (encodeParts record.parts)) :
    AddFloorTrade.decode tokens = some record := by
  have distinct : AddFloorTrade.tags.flatten.Nodup := by decide +kernel
  have possResend := readOptional_part [57, 55] record.possResend tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have maturityMonth := readOptional_part [50, 48, 48] record.maturityMonth tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have maturityDay := readOptional_part [50, 48, 53] record.maturityDay tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have multilegReportingType := readOptional_part [52, 52, 50] record.multilegReportingType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have comboOrder := readOptional_part [50, 50, 48, 48, 53] record.comboOrder tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  have execBroker := readOptional_part [55, 54] record.execBroker tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 9 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 10 (by decide +kernel)))
  have clearingOptionalData := readOptional_part [57, 51, 50, 52] record.clearingOptionalData tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 11 (by decide +kernel)))
  have clearingAccount := readRequired_part [52, 52, 48] record.clearingAccount tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 12 (by decide +kernel)))
  have clearingFirm := readOptional_part [52, 51, 57] record.clearingFirm tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 13 (by decide +kernel)))
  have floorTraderAcr := readRequired_part [50, 50, 48, 52, 57] record.floorTraderAcr tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 14 (by decide +kernel)))
  have contraBroker := readOptional_part [51, 55, 53] record.contraBroker tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 15 (by decide +kernel)))
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 16 (by decide +kernel)))
  have orderQty := readRequired_part [51, 56] record.orderQty tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 17 (by decide +kernel)))
  have price := readRequired_part [52, 52] record.price tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 18 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 19 (by decide +kernel)))
  have openClose := readRequired_part [55, 55] record.openClose tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 20 (by decide +kernel)))
  have floorTradeTime := readRequired_part [53, 49, 55, 57] record.floorTradeTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 21 (by decide +kernel)))
  have contraTrader := readRequired_part [51, 51, 55] record.contraTrader tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 22 (by decide +kernel)))
  simp only [AddFloorTrade.decode, possResend, clOrdId, symbol, maturityMonth, maturityDay, putOrCall, strikePrice, multilegReportingType, comboOrder, execBroker, account, clearingOptionalData, clearingAccount, clearingFirm, floorTraderAcr, contraBroker, side, orderQty, price, transactTime, openClose, floorTradeTime, contraTrader, some_bind] <;> rfl

theorem AddFloorTrade.taken (record : AddFloorTrade) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [57, 55] record.possResend (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48] record.maturityMonth (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [50, 48, 53] record.maturityDay (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [52, 52, 50] record.multilegReportingType (by decide) (by decide))
          (paired_cons pairing _ _ (paired_optional pairing [50, 50, 48, 48, 53] record.comboOrder (by decide) (by decide))
           (paired_cons pairing _ _ (paired_optional pairing [55, 54] record.execBroker (by decide) (by decide))
            (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
             (paired_cons pairing _ _ (paired_optional pairing [57, 51, 50, 52] record.clearingOptionalData (by decide) (by decide))
              (paired_cons pairing _ _ (paired_required pairing [52, 52, 48] record.clearingAccount (by decide) (by decide))
               (paired_cons pairing _ _ (paired_optional pairing [52, 51, 57] record.clearingFirm (by decide) (by decide))
                (paired_cons pairing _ _ (paired_required pairing [50, 50, 48, 52, 57] record.floorTraderAcr (by decide) (by decide))
                 (paired_cons pairing _ _ (paired_optional pairing [51, 55, 53] record.contraBroker (by decide) (by decide))
                  (paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
                   (paired_cons pairing _ _ (paired_required pairing [51, 56] record.orderQty (by decide) (by decide))
                    (paired_cons pairing _ _ (paired_required pairing [52, 52] record.price (by decide) (by decide))
                     (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
                      (paired_cons pairing _ _ (paired_required pairing [55, 55] record.openClose (by decide) (by decide))
                       (paired_cons pairing _ _ (paired_required pairing [53, 49, 55, 57] record.floorTradeTime (by decide) (by decide))
                        (paired_cons pairing _ _ (paired_required pairing [51, 51, 55] record.contraTrader (by decide) (by decide))
                         (paired_none pairing)))))))))))))))))))))))

structure DeleteFloorTrade where
  execId : Terminated 1  -- tag 17
  clOrdId : Terminated 1  -- tag 11
  symbol : Terminated 1  -- tag 55
  transactTime : Terminated 1  -- tag 60
  maturityMonth : Option (Terminated 1)  -- tag 200
  maturityDay : Option (Terminated 1)  -- tag 205
  putOrCall : Option (Terminated 1)  -- tag 201
  strikePrice : Option (Terminated 1)  -- tag 202
  side : Terminated 1  -- tag 54

def DeleteFloorTrade.parts (record : DeleteFloorTrade) : List Part :=
  [Part.required [49, 55] record.execId,
   Part.required [49, 49] record.clOrdId,
   Part.required [53, 53] record.symbol,
   Part.required [54, 48] record.transactTime,
   Part.optional [50, 48, 48] record.maturityMonth,
   Part.optional [50, 48, 53] record.maturityDay,
   Part.optional [50, 48, 49] record.putOrCall,
   Part.optional [50, 48, 50] record.strikePrice,
   Part.required [53, 52] record.side]

def DeleteFloorTrade.tags : List (List (List UInt8)) :=
  [[[49, 55]], [[49, 49]], [[53, 53]], [[54, 48]], [[50, 48, 48]], [[50, 48, 53]], [[50, 48, 49]], [[50, 48, 50]], [[53, 52]]]

theorem DeleteFloorTrade.shape (record : DeleteFloorTrade) : record.parts.map Part.tags = DeleteFloorTrade.tags := rfl

def DeleteFloorTrade.decode (tokens : List Token) : Option DeleteFloorTrade := do
  let execId ← readRequired [49, 55] tokens
  let clOrdId ← readRequired [49, 49] tokens
  let symbol ← readRequired [53, 53] tokens
  let transactTime ← readRequired [54, 48] tokens
  let maturityMonth ← readOptional [50, 48, 48] tokens
  let maturityDay ← readOptional [50, 48, 53] tokens
  let putOrCall ← readOptional [50, 48, 49] tokens
  let strikePrice ← readOptional [50, 48, 50] tokens
  let side ← readRequired [53, 52] tokens
  pure { execId, clOrdId, symbol, transactTime, maturityMonth, maturityDay, putOrCall, strikePrice, side }

theorem DeleteFloorTrade.decode_agrees (record : DeleteFloorTrade) (tokens : List Token)
    (agrees : ∀ tags ∈ DeleteFloorTrade.tags, select tags tokens = select tags (encodeParts record.parts)) :
    DeleteFloorTrade.decode tokens = some record := by
  have distinct : DeleteFloorTrade.tags.flatten.Nodup := by decide +kernel
  have execId := readRequired_part [49, 55] record.execId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have clOrdId := readRequired_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have symbol := readRequired_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have transactTime := readRequired_part [54, 48] record.transactTime tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have maturityMonth := readOptional_part [50, 48, 48] record.maturityMonth tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have maturityDay := readOptional_part [50, 48, 53] record.maturityDay tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have putOrCall := readOptional_part [50, 48, 49] record.putOrCall tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have strikePrice := readOptional_part [50, 48, 50] record.strikePrice tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  have side := readRequired_part [53, 52] record.side tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 8 (by decide +kernel)))
  simp only [DeleteFloorTrade.decode, execId, clOrdId, symbol, transactTime, maturityMonth, maturityDay, putOrCall, strikePrice, side, some_bind] <;> rfl

theorem DeleteFloorTrade.taken (record : DeleteFloorTrade) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_required pairing [49, 55] record.execId (by decide) (by decide))
   (paired_cons pairing _ _ (paired_required pairing [49, 49] record.clOrdId (by decide) (by decide))
    (paired_cons pairing _ _ (paired_required pairing [53, 53] record.symbol (by decide) (by decide))
     (paired_cons pairing _ _ (paired_required pairing [54, 48] record.transactTime (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [50, 48, 48] record.maturityMonth (by decide) (by decide))
       (paired_cons pairing _ _ (paired_optional pairing [50, 48, 53] record.maturityDay (by decide) (by decide))
        (paired_cons pairing _ _ (paired_optional pairing [50, 48, 49] record.putOrCall (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [50, 48, 50] record.strikePrice (by decide) (by decide))
          (paired_cons pairing _ _ (paired_required pairing [53, 52] record.side (by decide) (by decide))
           (paired_none pairing)))))))))

structure SecurityDefinition where
  clOrdId : Option (Terminated 1)  -- tag 11
  securityType : Option (Terminated 1)  -- tag 167
  account : Option (Terminated 1)  -- tag 1
  symbol : Option (Terminated 1)  -- tag 55
  securityResponseType : Option (Terminated 1)  -- tag 323
  noLegs : List NoLegs  -- tag 555
  noOfSecurities : Option (Terminated 1)  -- tag 8641
  text : Option (Terminated 1)  -- tag 58

def SecurityDefinition.parts (record : SecurityDefinition) : List Part :=
  [Part.optional [49, 49] record.clOrdId,
   Part.optional [49, 54, 55] record.securityType,
   Part.optional [49] record.account,
   Part.optional [53, 53] record.symbol,
   Part.optional [51, 50, 51] record.securityResponseType,
   Part.group [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within record.noLegs,
   Part.optional [56, 54, 52, 49] record.noOfSecurities,
   Part.optional [53, 56] record.text]

def SecurityDefinition.tags : List (List (List UInt8)) :=
  [[[49, 49]], [[49, 54, 55]], [[49]], [[53, 53]], [[51, 50, 51]], [53, 53, 53] :: NoLegs.members, [[56, 54, 52, 49]], [[53, 56]]]

theorem SecurityDefinition.shape (record : SecurityDefinition) : record.parts.map Part.tags = SecurityDefinition.tags := rfl

def SecurityDefinition.decode (tokens : List Token) : Option SecurityDefinition := do
  let clOrdId ← readOptional [49, 49] tokens
  let securityType ← readOptional [49, 54, 55] tokens
  let account ← readOptional [49] tokens
  let symbol ← readOptional [53, 53] tokens
  let securityResponseType ← readOptional [51, 50, 51] tokens
  let noLegs ← readGroup [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.decode tokens
  let noOfSecurities ← readOptional [56, 54, 52, 49] tokens
  let text ← readOptional [53, 56] tokens
  pure { clOrdId, securityType, account, symbol, securityResponseType, noLegs, noOfSecurities, text }

theorem SecurityDefinition.decode_agrees (record : SecurityDefinition) (tokens : List Token)
    (agrees : ∀ tags ∈ SecurityDefinition.tags, select tags tokens = select tags (encodeParts record.parts)) :
    SecurityDefinition.decode tokens = some record := by
  have distinct : SecurityDefinition.tags.flatten.Nodup := by decide +kernel
  have clOrdId := readOptional_part [49, 49] record.clOrdId tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 0 (by decide +kernel)))
  have securityType := readOptional_part [49, 54, 55] record.securityType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 1 (by decide +kernel)))
  have account := readOptional_part [49] record.account tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 2 (by decide +kernel)))
  have symbol := readOptional_part [53, 53] record.symbol tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 3 (by decide +kernel)))
  have securityResponseType := readOptional_part [51, 50, 51] record.securityResponseType tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 4 (by decide +kernel)))
  have noLegs := readGroup_part [53, 53, 53] [54, 53, 52] NoLegs.members NoLegs.encode NoLegs.within NoLegs.decode NoLegs.decode_encode NoLegs.led record.noLegs tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 5 (by decide +kernel)))
  have noOfSecurities := readOptional_part [56, 54, 52, 49] record.noOfSecurities tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 6 (by decide +kernel)))
  have text := readOptional_part [53, 56] record.text tokens
    ((agrees _ (by decide +kernel)).trans (select_part _ _ record.shape distinct 7 (by decide +kernel)))
  simp only [SecurityDefinition.decode, clOrdId, securityType, account, symbol, securityResponseType, noLegs, noOfSecurities, text, some_bind] <;> rfl

theorem SecurityDefinition.taken (record : SecurityDefinition) : Paired pairing (encodeParts record.parts) :=
  paired_cons pairing _ _ (paired_optional pairing [49, 49] record.clOrdId (by decide) (by decide))
   (paired_cons pairing _ _ (paired_optional pairing [49, 54, 55] record.securityType (by decide) (by decide))
    (paired_cons pairing _ _ (paired_optional pairing [49] record.account (by decide) (by decide))
     (paired_cons pairing _ _ (paired_optional pairing [53, 53] record.symbol (by decide) (by decide))
      (paired_cons pairing _ _ (paired_optional pairing [51, 50, 51] record.securityResponseType (by decide) (by decide))
       (paired_cons pairing _ _ (paired_group pairing [53, 53, 53] NoLegs.members NoLegs.encode NoLegs.within (by decide) (by decide) NoLegs.taken record.noLegs)
        (paired_cons pairing _ _ (paired_optional pairing [56, 54, 52, 49] record.noOfSecurities (by decide) (by decide))
         (paired_cons pairing _ _ (paired_optional pairing [53, 56] record.text (by decide) (by decide))
          (paired_none pairing))))))))

inductive Message where
  | logonandCarriedOrderRestatement (header : Header) (r0 : LogonandCarriedOrderRestatement)
  | heartbeat (header : Header) (r0 : Heartbeat)
  | testRequest (header : Header) (r0 : TestRequest)
  | resendRequest (header : Header) (r0 : ResendRequest)
  | reject (header : Header) (r0 : Reject)
  | sequenceReset (header : Header) (r0 : SequenceReset)
  | logout (header : Header) (r0 : Logout)
  | newOrderSingle (header : Header) (r0 : NewOrderSingle)
  | newOrderCross (header : Header) (r0 : NewOrderCross)
  | newOrderCrossMultileg (header : Header) (r0 : NewOrderCrossMultileg)
  | newOrderMultileg (header : Header) (r0 : NewOrderMultileg)
  | securityDefinitionRequest (header : Header) (r0 : SecurityDefinitionRequest)
  | orderCancelRequest (header : Header) (r0 : OrderCancelRequest)
  | orderCancelReplaceRequest (header : Header) (r0 : OrderCancelReplaceRequest)
  | floorTradeConfirmation (header : Header) (r0 : FloorTradeConfirmation)
  | addFloorTrade (header : Header) (r0 : AddFloorTrade)
  | deleteFloorTrade (header : Header) (r0 : DeleteFloorTrade)
  | securityDefinition (header : Header) (r0 : SecurityDefinition)

def Message.tokens : Message → List Token
  | .logonandCarriedOrderRestatement header r0 => ⟨[51, 53], [65]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .heartbeat header r0 => ⟨[51, 53], [48]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .testRequest header r0 => ⟨[51, 53], [49]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .resendRequest header r0 => ⟨[51, 53], [50]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .reject header r0 => ⟨[51, 53], [51]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .sequenceReset header r0 => ⟨[51, 53], [52]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .logout header r0 => ⟨[51, 53], [53]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .newOrderSingle header r0 => ⟨[51, 53], [68]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .newOrderCross header r0 => ⟨[51, 53], [115]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .newOrderCrossMultileg header r0 => ⟨[51, 53], [65, 115]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .newOrderMultileg header r0 => ⟨[51, 53], [65, 66]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .securityDefinitionRequest header r0 => ⟨[51, 53], [99]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .orderCancelRequest header r0 => ⟨[51, 53], [70]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .orderCancelReplaceRequest header r0 => ⟨[51, 53], [71]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .floorTradeConfirmation header r0 => ⟨[51, 53], [85, 48, 51]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .addFloorTrade header r0 => ⟨[51, 53], [85, 48, 49]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .deleteFloorTrade header r0 => ⟨[51, 53], [85, 48, 50]⟩ :: encodeParts (header.parts ++ r0.parts)
  | .securityDefinition header r0 => ⟨[51, 53], [100]⟩ :: encodeParts (header.parts ++ r0.parts)

def Message.decode : List Token → Option Message
  | [] => none
  | token :: rest =>
    if token.tag = [51, 53] then
      if token.value = [65] then
        if known (Header.tags ++ LogonandCarriedOrderRestatement.tags) rest then do
          let header ← Header.decode rest
          let r0 ← LogonandCarriedOrderRestatement.decode rest
          pure (.logonandCarriedOrderRestatement header r0)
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
      else if token.value = [51] then
        if known (Header.tags ++ Reject.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Reject.decode rest
          pure (.reject header r0)
        else none
      else if token.value = [52] then
        if known (Header.tags ++ SequenceReset.tags) rest then do
          let header ← Header.decode rest
          let r0 ← SequenceReset.decode rest
          pure (.sequenceReset header r0)
        else none
      else if token.value = [53] then
        if known (Header.tags ++ Logout.tags) rest then do
          let header ← Header.decode rest
          let r0 ← Logout.decode rest
          pure (.logout header r0)
        else none
      else if token.value = [68] then
        if known (Header.tags ++ NewOrderSingle.tags) rest then do
          let header ← Header.decode rest
          let r0 ← NewOrderSingle.decode rest
          pure (.newOrderSingle header r0)
        else none
      else if token.value = [115] then
        if known (Header.tags ++ NewOrderCross.tags) rest then do
          let header ← Header.decode rest
          let r0 ← NewOrderCross.decode rest
          pure (.newOrderCross header r0)
        else none
      else if token.value = [65, 115] then
        if known (Header.tags ++ NewOrderCrossMultileg.tags) rest then do
          let header ← Header.decode rest
          let r0 ← NewOrderCrossMultileg.decode rest
          pure (.newOrderCrossMultileg header r0)
        else none
      else if token.value = [65, 66] then
        if known (Header.tags ++ NewOrderMultileg.tags) rest then do
          let header ← Header.decode rest
          let r0 ← NewOrderMultileg.decode rest
          pure (.newOrderMultileg header r0)
        else none
      else if token.value = [99] then
        if known (Header.tags ++ SecurityDefinitionRequest.tags) rest then do
          let header ← Header.decode rest
          let r0 ← SecurityDefinitionRequest.decode rest
          pure (.securityDefinitionRequest header r0)
        else none
      else if token.value = [70] then
        if known (Header.tags ++ OrderCancelRequest.tags) rest then do
          let header ← Header.decode rest
          let r0 ← OrderCancelRequest.decode rest
          pure (.orderCancelRequest header r0)
        else none
      else if token.value = [71] then
        if known (Header.tags ++ OrderCancelReplaceRequest.tags) rest then do
          let header ← Header.decode rest
          let r0 ← OrderCancelReplaceRequest.decode rest
          pure (.orderCancelReplaceRequest header r0)
        else none
      else if token.value = [85, 48, 51] then
        if known (Header.tags ++ FloorTradeConfirmation.tags) rest then do
          let header ← Header.decode rest
          let r0 ← FloorTradeConfirmation.decode rest
          pure (.floorTradeConfirmation header r0)
        else none
      else if token.value = [85, 48, 49] then
        if known (Header.tags ++ AddFloorTrade.tags) rest then do
          let header ← Header.decode rest
          let r0 ← AddFloorTrade.decode rest
          pure (.addFloorTrade header r0)
        else none
      else if token.value = [85, 48, 50] then
        if known (Header.tags ++ DeleteFloorTrade.tags) rest then do
          let header ← Header.decode rest
          let r0 ← DeleteFloorTrade.decode rest
          pure (.deleteFloorTrade header r0)
        else none
      else if token.value = [100] then
        if known (Header.tags ++ SecurityDefinition.tags) rest then do
          let header ← Header.decode rest
          let r0 ← SecurityDefinition.decode rest
          pure (.securityDefinition header r0)
        else none
      else none
    else none

theorem Message.decode_logonandCarriedOrderRestatement (header : Header) (r0 : LogonandCarriedOrderRestatement) :
    Message.decode (Message.tokens (.logonandCarriedOrderRestatement header r0)) = some (.logonandCarriedOrderRestatement header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (LogonandCarriedOrderRestatement.tags) rfl rfl (by decide +kernel))
  have c1 := LogonandCarriedOrderRestatement.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (LogonandCarriedOrderRestatement.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ LogonandCarriedOrderRestatement.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, some_bind] <;> rfl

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

theorem Message.decode_reject (header : Header) (r0 : Reject) :
    Message.decode (Message.tokens (.reject header r0)) = some (.reject header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Reject.tags) rfl rfl (by decide +kernel))
  have c1 := Reject.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Reject.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Reject.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_sequenceReset (header : Header) (r0 : SequenceReset) :
    Message.decode (Message.tokens (.sequenceReset header r0)) = some (.sequenceReset header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (SequenceReset.tags) rfl rfl (by decide +kernel))
  have c1 := SequenceReset.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (SequenceReset.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ SequenceReset.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_logout (header : Header) (r0 : Logout) :
    Message.decode (Message.tokens (.logout header r0)) = some (.logout header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (Logout.tags) rfl rfl (by decide +kernel))
  have c1 := Logout.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (Logout.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ Logout.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_newOrderSingle (header : Header) (r0 : NewOrderSingle) :
    Message.decode (Message.tokens (.newOrderSingle header r0)) = some (.newOrderSingle header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderSingle.tags) rfl rfl (by decide +kernel))
  have c1 := NewOrderSingle.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderSingle.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ NewOrderSingle.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_newOrderCross (header : Header) (r0 : NewOrderCross) :
    Message.decode (Message.tokens (.newOrderCross header r0)) = some (.newOrderCross header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderCross.tags) rfl rfl (by decide +kernel))
  have c1 := NewOrderCross.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderCross.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ NewOrderCross.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_newOrderCrossMultileg (header : Header) (r0 : NewOrderCrossMultileg) :
    Message.decode (Message.tokens (.newOrderCrossMultileg header r0)) = some (.newOrderCrossMultileg header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderCrossMultileg.tags) rfl rfl (by decide +kernel))
  have c1 := NewOrderCrossMultileg.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderCrossMultileg.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ NewOrderCrossMultileg.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_newOrderMultileg (header : Header) (r0 : NewOrderMultileg) :
    Message.decode (Message.tokens (.newOrderMultileg header r0)) = some (.newOrderMultileg header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderMultileg.tags) rfl rfl (by decide +kernel))
  have c1 := NewOrderMultileg.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (NewOrderMultileg.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ NewOrderMultileg.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_securityDefinitionRequest (header : Header) (r0 : SecurityDefinitionRequest) :
    Message.decode (Message.tokens (.securityDefinitionRequest header r0)) = some (.securityDefinitionRequest header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (SecurityDefinitionRequest.tags) rfl rfl (by decide +kernel))
  have c1 := SecurityDefinitionRequest.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (SecurityDefinitionRequest.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ SecurityDefinitionRequest.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_orderCancelRequest (header : Header) (r0 : OrderCancelRequest) :
    Message.decode (Message.tokens (.orderCancelRequest header r0)) = some (.orderCancelRequest header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (OrderCancelRequest.tags) rfl rfl (by decide +kernel))
  have c1 := OrderCancelRequest.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (OrderCancelRequest.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ OrderCancelRequest.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_orderCancelReplaceRequest (header : Header) (r0 : OrderCancelReplaceRequest) :
    Message.decode (Message.tokens (.orderCancelReplaceRequest header r0)) = some (.orderCancelReplaceRequest header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (OrderCancelReplaceRequest.tags) rfl rfl (by decide +kernel))
  have c1 := OrderCancelReplaceRequest.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (OrderCancelReplaceRequest.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ OrderCancelReplaceRequest.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_floorTradeConfirmation (header : Header) (r0 : FloorTradeConfirmation) :
    Message.decode (Message.tokens (.floorTradeConfirmation header r0)) = some (.floorTradeConfirmation header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (FloorTradeConfirmation.tags) rfl rfl (by decide +kernel))
  have c1 := FloorTradeConfirmation.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (FloorTradeConfirmation.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ FloorTradeConfirmation.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_addFloorTrade (header : Header) (r0 : AddFloorTrade) :
    Message.decode (Message.tokens (.addFloorTrade header r0)) = some (.addFloorTrade header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (AddFloorTrade.tags) rfl rfl (by decide +kernel))
  have c1 := AddFloorTrade.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (AddFloorTrade.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ AddFloorTrade.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_deleteFloorTrade (header : Header) (r0 : DeleteFloorTrade) :
    Message.decode (Message.tokens (.deleteFloorTrade header r0)) = some (.deleteFloorTrade header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (DeleteFloorTrade.tags) rfl rfl (by decide +kernel))
  have c1 := DeleteFloorTrade.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (DeleteFloorTrade.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ DeleteFloorTrade.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_securityDefinition (header : Header) (r0 : SecurityDefinition) :
    Message.decode (Message.tokens (.securityDefinition header r0)) = some (.securityDefinition header r0) := by
  have c0 := Header.decode_agrees header _ (agrees_slice ([]) (header.parts) (r0.parts) ([]) (Header.tags) (SecurityDefinition.tags) rfl rfl (by decide +kernel))
  have c1 := SecurityDefinition.decode_agrees r0 _ (agrees_slice (header.parts) (r0.parts) ([]) (Header.tags) (SecurityDefinition.tags) ([]) rfl rfl (by decide +kernel))
  have knows := known_parts (header.parts ++ r0.parts) (Header.tags ++ SecurityDefinition.tags) rfl
  simp only [List.nil_append, List.append_nil] at c0 c1 knows
  simp +decide only [Message.tokens, Message.decode, knows, c0, c1, ite_true, ite_false, some_bind] <;> rfl

theorem Message.decode_tokens (message : Message) : Message.decode message.tokens = some message := by
  cases message with
  | logonandCarriedOrderRestatement header r0 => exact Message.decode_logonandCarriedOrderRestatement header r0
  | heartbeat header r0 => exact Message.decode_heartbeat header r0
  | testRequest header r0 => exact Message.decode_testRequest header r0
  | resendRequest header r0 => exact Message.decode_resendRequest header r0
  | reject header r0 => exact Message.decode_reject header r0
  | sequenceReset header r0 => exact Message.decode_sequenceReset header r0
  | logout header r0 => exact Message.decode_logout header r0
  | newOrderSingle header r0 => exact Message.decode_newOrderSingle header r0
  | newOrderCross header r0 => exact Message.decode_newOrderCross header r0
  | newOrderCrossMultileg header r0 => exact Message.decode_newOrderCrossMultileg header r0
  | newOrderMultileg header r0 => exact Message.decode_newOrderMultileg header r0
  | securityDefinitionRequest header r0 => exact Message.decode_securityDefinitionRequest header r0
  | orderCancelRequest header r0 => exact Message.decode_orderCancelRequest header r0
  | orderCancelReplaceRequest header r0 => exact Message.decode_orderCancelReplaceRequest header r0
  | floorTradeConfirmation header r0 => exact Message.decode_floorTradeConfirmation header r0
  | addFloorTrade header r0 => exact Message.decode_addFloorTrade header r0
  | deleteFloorTrade header r0 => exact Message.decode_deleteFloorTrade header r0
  | securityDefinition header r0 => exact Message.decode_securityDefinition header r0

def Message.encode (message : Message) : List UInt8 := encodeTokens message.tokens

def Message.decodeBytes (bytes : List UInt8) : Option Message := do
  let tokens ← decodeTokens pairing bytes.length bytes
  Message.decode tokens

theorem Message.decodeBytes_logonandCarriedOrderRestatement (header : Header) (r0 : LogonandCarriedOrderRestatement) :
    Message.decodeBytes (Message.encode (.logonandCarriedOrderRestatement header r0)) = some (.logonandCarriedOrderRestatement header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (LogonandCarriedOrderRestatement.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_logonandCarriedOrderRestatement header r0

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

theorem Message.decodeBytes_reject (header : Header) (r0 : Reject) :
    Message.decodeBytes (Message.encode (.reject header r0)) = some (.reject header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [51]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Reject.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_reject header r0

theorem Message.decodeBytes_sequenceReset (header : Header) (r0 : SequenceReset) :
    Message.decodeBytes (Message.encode (.sequenceReset header r0)) = some (.sequenceReset header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [52]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (SequenceReset.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_sequenceReset header r0

theorem Message.decodeBytes_logout (header : Header) (r0 : Logout) :
    Message.decodeBytes (Message.encode (.logout header r0)) = some (.logout header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [53]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (Logout.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_logout header r0

theorem Message.decodeBytes_newOrderSingle (header : Header) (r0 : NewOrderSingle) :
    Message.decodeBytes (Message.encode (.newOrderSingle header r0)) = some (.newOrderSingle header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [68]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (NewOrderSingle.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_newOrderSingle header r0

theorem Message.decodeBytes_newOrderCross (header : Header) (r0 : NewOrderCross) :
    Message.decodeBytes (Message.encode (.newOrderCross header r0)) = some (.newOrderCross header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [115]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (NewOrderCross.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_newOrderCross header r0

theorem Message.decodeBytes_newOrderCrossMultileg (header : Header) (r0 : NewOrderCrossMultileg) :
    Message.decodeBytes (Message.encode (.newOrderCrossMultileg header r0)) = some (.newOrderCrossMultileg header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65, 115]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (NewOrderCrossMultileg.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_newOrderCrossMultileg header r0

theorem Message.decodeBytes_newOrderMultileg (header : Header) (r0 : NewOrderMultileg) :
    Message.decodeBytes (Message.encode (.newOrderMultileg header r0)) = some (.newOrderMultileg header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [65, 66]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (NewOrderMultileg.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_newOrderMultileg header r0

theorem Message.decodeBytes_securityDefinitionRequest (header : Header) (r0 : SecurityDefinitionRequest) :
    Message.decodeBytes (Message.encode (.securityDefinitionRequest header r0)) = some (.securityDefinitionRequest header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [99]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (SecurityDefinitionRequest.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_securityDefinitionRequest header r0

theorem Message.decodeBytes_orderCancelRequest (header : Header) (r0 : OrderCancelRequest) :
    Message.decodeBytes (Message.encode (.orderCancelRequest header r0)) = some (.orderCancelRequest header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [70]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (OrderCancelRequest.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_orderCancelRequest header r0

theorem Message.decodeBytes_orderCancelReplaceRequest (header : Header) (r0 : OrderCancelReplaceRequest) :
    Message.decodeBytes (Message.encode (.orderCancelReplaceRequest header r0)) = some (.orderCancelReplaceRequest header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [71]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (OrderCancelReplaceRequest.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_orderCancelReplaceRequest header r0

theorem Message.decodeBytes_floorTradeConfirmation (header : Header) (r0 : FloorTradeConfirmation) :
    Message.decodeBytes (Message.encode (.floorTradeConfirmation header r0)) = some (.floorTradeConfirmation header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [85, 48, 51]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (FloorTradeConfirmation.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_floorTradeConfirmation header r0

theorem Message.decodeBytes_addFloorTrade (header : Header) (r0 : AddFloorTrade) :
    Message.decodeBytes (Message.encode (.addFloorTrade header r0)) = some (.addFloorTrade header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [85, 48, 49]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (AddFloorTrade.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_addFloorTrade header r0

theorem Message.decodeBytes_deleteFloorTrade (header : Header) (r0 : DeleteFloorTrade) :
    Message.decodeBytes (Message.encode (.deleteFloorTrade header r0)) = some (.deleteFloorTrade header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [85, 48, 50]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (DeleteFloorTrade.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_deleteFloorTrade header r0

theorem Message.decodeBytes_securityDefinition (header : Header) (r0 : SecurityDefinition) :
    Message.decodeBytes (Message.encode (.securityDefinition header r0)) = some (.securityDefinition header r0) := by
  have tokens := decodeTokens_message pairing ⟨[51, 53], [100]⟩ (header.parts ++ r0.parts)
    (by decide) (by decide) (by decide) (paired_parts pairing (header.parts) (r0.parts) (Header.taken header) (SecurityDefinition.taken r0))
  simp only [Message.decodeBytes, Message.encode, Message.tokens] at tokens ⊢
  rw [tokens, some_bind]
  exact Message.decode_securityDefinition header r0

theorem Message.decodeBytes_encode (message : Message) : Message.decodeBytes message.encode = some message := by
  cases message with
  | logonandCarriedOrderRestatement header r0 => exact Message.decodeBytes_logonandCarriedOrderRestatement header r0
  | heartbeat header r0 => exact Message.decodeBytes_heartbeat header r0
  | testRequest header r0 => exact Message.decodeBytes_testRequest header r0
  | resendRequest header r0 => exact Message.decodeBytes_resendRequest header r0
  | reject header r0 => exact Message.decodeBytes_reject header r0
  | sequenceReset header r0 => exact Message.decodeBytes_sequenceReset header r0
  | logout header r0 => exact Message.decodeBytes_logout header r0
  | newOrderSingle header r0 => exact Message.decodeBytes_newOrderSingle header r0
  | newOrderCross header r0 => exact Message.decodeBytes_newOrderCross header r0
  | newOrderCrossMultileg header r0 => exact Message.decodeBytes_newOrderCrossMultileg header r0
  | newOrderMultileg header r0 => exact Message.decodeBytes_newOrderMultileg header r0
  | securityDefinitionRequest header r0 => exact Message.decodeBytes_securityDefinitionRequest header r0
  | orderCancelRequest header r0 => exact Message.decodeBytes_orderCancelRequest header r0
  | orderCancelReplaceRequest header r0 => exact Message.decodeBytes_orderCancelReplaceRequest header r0
  | floorTradeConfirmation header r0 => exact Message.decodeBytes_floorTradeConfirmation header r0
  | addFloorTrade header r0 => exact Message.decodeBytes_addFloorTrade header r0
  | deleteFloorTrade header r0 => exact Message.decodeBytes_deleteFloorTrade header r0
  | securityDefinition header r0 => exact Message.decodeBytes_securityDefinition header r0

/-- BeginString as the venue fixes it: FIX.4.2 -/
def begin : List UInt8 := [56, 61, 70, 73, 88, 46, 52, 46, 50, 1]

def Packet.encode (message : Message) : List UInt8 := encodeFix begin Message.encode message

def Packet.decode (bytes : List UInt8) : Option (Message × List UInt8) := decodeFix begin Message.decodeBytes bytes

theorem Packet.decode_encode (message : Message) (rest : List UInt8) :
    Packet.decode (Packet.encode message ++ rest) = some (message, rest) :=
  decodeFix_encodeFix begin Message.encode Message.decodeBytes Message.decodeBytes_encode message rest

end Omi.CboeC1optionsOrderentryFixV2825Client
