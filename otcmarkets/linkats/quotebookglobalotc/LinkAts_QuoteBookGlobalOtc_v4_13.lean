import Wire

/-!
# OTC Markets Group  v4.13

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Packet Flag is a bit field set, proven as its 1 byte integer rather than bit by bit

Note: a Heartbeat of 1 marks Heartbeat Packet and carries no messages; the decoder reads it as a
count and the encoder never writes it

Note: Security Flags is a bit field set, proven as its 1 byte integer rather than bit by bit

Note: Quote Flags is a bit field set, proven as its 1 byte integer rather than bit by bit

Note: Extended Quote Flags is a bit field set, proven as its 1 byte integer rather than bit by bit

License: MIT No Attribution
-/

namespace Omi.OtcmarketsLinkatsQuotebookglobalotcLinkV413

/-- Reporting Status: one byte code -/
def ReportingStatus.codes : List UInt8 :=
  [0x41, 0x42, 0x43, 0x46, 0x47, 0x49, 0x4E, 0x4F, 0x52, 0x56, 0x57]

inductive ReportingStatus where
  | alternativeReporting -- Alternative Reporting
  | bankThrift -- Bank Thrift
  | secReportingRegCf -- Sec Reporting Reg Cf
  | secReporting -- Sec Reporting
  | internationalReporting -- International Reporting
  | insuranceCompany -- Insurance Company
  | noReporting -- No Reporting
  | otherReporting -- Other Reporting
  | finraReporting -- Finra Reporting
  | secInvestmentCompany -- Sec Investment Company
  | secReportingRegA -- Sec Reporting Reg A
  | unlisted (byte : { byte : UInt8 // byte ∉ ReportingStatus.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ReportingStatus

def toByte : ReportingStatus → UInt8
  | .alternativeReporting => 0x41
  | .bankThrift => 0x42
  | .secReportingRegCf => 0x43
  | .secReporting => 0x46
  | .internationalReporting => 0x47
  | .insuranceCompany => 0x49
  | .noReporting => 0x4E
  | .otherReporting => 0x4F
  | .finraReporting => 0x52
  | .secInvestmentCompany => 0x56
  | .secReportingRegA => 0x57
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ReportingStatus :=
  if byte = 0x41 then .alternativeReporting
  else if byte = 0x42 then .bankThrift
  else if byte = 0x43 then .secReportingRegCf
  else if byte = 0x46 then .secReporting
  else if byte = 0x47 then .internationalReporting
  else if byte = 0x49 then .insuranceCompany
  else if byte = 0x4E then .noReporting
  else if byte = 0x4F then .otherReporting
  else if byte = 0x52 then .finraReporting
  else if byte = 0x56 then .secInvestmentCompany
  else .secReportingRegA

def ofByte (byte : UInt8) : ReportingStatus :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ReportingStatus) : ofByte value.toByte = value := by
  cases value with
  | alternativeReporting => decide
  | bankThrift => decide
  | secReportingRegCf => decide
  | secReporting => decide
  | internationalReporting => decide
  | insuranceCompany => decide
  | noReporting => decide
  | otherReporting => decide
  | finraReporting => decide
  | secInvestmentCompany => decide
  | secReportingRegA => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ReportingStatus) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ReportingStatus × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ReportingStatus) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ReportingStatus) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ReportingStatus) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ReportingStatus

/-- Security Status: one byte code -/
def SecurityStatus.codes : List UInt8 :=
  [0x41, 0x51, 0x53, 0x48, 0x49, 0x52, 0x44]

inductive SecurityStatus where
  | active -- Active
  | quoteOnly -- Quote Only
  | suspended -- Suspended
  | halted -- Halted
  | internalHalt -- Internal Halt
  | revoked -- Revoked
  | deleted -- Deleted
  | unlisted (byte : { byte : UInt8 // byte ∉ SecurityStatus.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SecurityStatus

def toByte : SecurityStatus → UInt8
  | .active => 0x41
  | .quoteOnly => 0x51
  | .suspended => 0x53
  | .halted => 0x48
  | .internalHalt => 0x49
  | .revoked => 0x52
  | .deleted => 0x44
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SecurityStatus :=
  if byte = 0x41 then .active
  else if byte = 0x51 then .quoteOnly
  else if byte = 0x53 then .suspended
  else if byte = 0x48 then .halted
  else if byte = 0x49 then .internalHalt
  else if byte = 0x52 then .revoked
  else .deleted

def ofByte (byte : UInt8) : SecurityStatus :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SecurityStatus) : ofByte value.toByte = value := by
  cases value with
  | active => decide
  | quoteOnly => decide
  | suspended => decide
  | halted => decide
  | internalHalt => decide
  | revoked => decide
  | deleted => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SecurityStatus) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SecurityStatus × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SecurityStatus) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SecurityStatus) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SecurityStatus) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SecurityStatus

/-- Start Of Spin Message: 17 bytes -/
structure StartOfSpinMessage where
  channelSeqNum : BitVec 32
  spinType : BitVec 8
  spinStartTimeMilli : BitVec 64
  spinLastSeqNum : BitVec 32
  deriving DecidableEq, Repr

namespace StartOfSpinMessage

def encode (message : StartOfSpinMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 1 message.spinType
    ++ (encodeUInt 8 message.spinStartTimeMilli
    ++ (encodeUInt 4 message.spinLastSeqNum)))

def decode (bytes : List UInt8) : Option (StartOfSpinMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (spinType, bytes) ← decodeUInt 1 bytes
  let (spinStartTimeMilli, bytes) ← decodeUInt 8 bytes
  let (spinLastSeqNum, bytes) ← decodeUInt 4 bytes
  pure ({ channelSeqNum, spinType, spinStartTimeMilli, spinLastSeqNum }, bytes)

@[simp] theorem encode_length (message : StartOfSpinMessage) : (encode message).length = 17 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : StartOfSpinMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StartOfSpinMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end StartOfSpinMessage

/-- End Of Spin Message: 21 bytes -/
structure EndOfSpinMessage where
  channelSeqNum : BitVec 32
  spinType : BitVec 8
  spinMsgCt : BitVec 32
  spinEndTimeMilli : BitVec 64
  spinLastSeqNum : BitVec 32
  deriving DecidableEq, Repr

namespace EndOfSpinMessage

def encode (message : EndOfSpinMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 1 message.spinType
    ++ (encodeUInt 4 message.spinMsgCt
    ++ (encodeUInt 8 message.spinEndTimeMilli
    ++ (encodeUInt 4 message.spinLastSeqNum))))

def decode (bytes : List UInt8) : Option (EndOfSpinMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (spinType, bytes) ← decodeUInt 1 bytes
  let (spinMsgCt, bytes) ← decodeUInt 4 bytes
  let (spinEndTimeMilli, bytes) ← decodeUInt 8 bytes
  let (spinLastSeqNum, bytes) ← decodeUInt 4 bytes
  pure ({ channelSeqNum, spinType, spinMsgCt, spinEndTimeMilli, spinLastSeqNum }, bytes)

@[simp] theorem encode_length (message : EndOfSpinMessage) : (encode message).length = 21 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : EndOfSpinMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EndOfSpinMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end EndOfSpinMessage

/-- Market Open Message: 20 bytes -/
structure MarketOpenMessage where
  channelSeqNum : BitVec 32
  marketOpen : BitVec 64
  marketClose : BitVec 64
  deriving DecidableEq, Repr

namespace MarketOpenMessage

def encode (message : MarketOpenMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 8 message.marketOpen
    ++ (encodeUInt 8 message.marketClose))

def decode (bytes : List UInt8) : Option (MarketOpenMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (marketOpen, bytes) ← decodeUInt 8 bytes
  let (marketClose, bytes) ← decodeUInt 8 bytes
  pure ({ channelSeqNum, marketOpen, marketClose }, bytes)

@[simp] theorem encode_length (message : MarketOpenMessage) : (encode message).length = 20 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : MarketOpenMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketOpenMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MarketOpenMessage

/-- Market Close Message: 16 bytes -/
structure MarketCloseMessage where
  channelSeqNum : BitVec 32
  marketCloseTimeMilli : BitVec 64
  marketMsgCt : BitVec 32
  deriving DecidableEq, Repr

namespace MarketCloseMessage

def encode (message : MarketCloseMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 8 message.marketCloseTimeMilli
    ++ (encodeUInt 4 message.marketMsgCt))

def decode (bytes : List UInt8) : Option (MarketCloseMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (marketCloseTimeMilli, bytes) ← decodeUInt 8 bytes
  let (marketMsgCt, bytes) ← decodeUInt 4 bytes
  pure ({ channelSeqNum, marketCloseTimeMilli, marketMsgCt }, bytes)

@[simp] theorem encode_length (message : MarketCloseMessage) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : MarketCloseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketCloseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MarketCloseMessage

/-- Security Message: 32 bytes -/
structure SecurityMessage where
  channelSeqNum : BitVec 32
  symbol : Alpha 10
  lastUpdateMilli : BitVec 64
  securityAction : BitVec 8
  assetClass : BitVec 8
  securityId : BitVec 32
  securityFlags : BitVec 8
  tier : BitVec 8
  reportingStatus : ReportingStatus
  securityStatus : SecurityStatus
  deriving DecidableEq, Repr

namespace SecurityMessage

def encode (message : SecurityMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (Alpha.encode message.symbol
    ++ (encodeUInt 8 message.lastUpdateMilli
    ++ (encodeUInt 1 message.securityAction
    ++ (encodeUInt 1 message.assetClass
    ++ (encodeUInt 4 message.securityId
    ++ (encodeUIntLE 1 message.securityFlags
    ++ (encodeUInt 1 message.tier
    ++ (ReportingStatus.encode message.reportingStatus
    ++ (SecurityStatus.encode message.securityStatus)))))))))

def decode (bytes : List UInt8) : Option (SecurityMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (symbol, bytes) ← Alpha.decode 10 bytes
  let (lastUpdateMilli, bytes) ← decodeUInt 8 bytes
  let (securityAction, bytes) ← decodeUInt 1 bytes
  let (assetClass, bytes) ← decodeUInt 1 bytes
  let (securityId, bytes) ← decodeUInt 4 bytes
  let (securityFlags, bytes) ← decodeUIntLE 1 bytes
  let (tier, bytes) ← decodeUInt 1 bytes
  let (reportingStatus, bytes) ← ReportingStatus.decode bytes
  let (securityStatus, bytes) ← SecurityStatus.decode bytes
  pure ({ channelSeqNum, symbol, lastUpdateMilli, securityAction, assetClass, securityId, securityFlags, tier, reportingStatus, securityStatus }, bytes)

@[simp] theorem encode_length (message : SecurityMessage) : (encode message).length = 32 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, ReportingStatus.encode_length, SecurityStatus.encode_length]

theorem encode_length_pos (message : SecurityMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ReportingStatus.decode_encode, some_bind]
  dsimp only
  rw [SecurityStatus.decode_encode, some_bind]
  rfl

end SecurityMessage

/-- Quote Message: 63 bytes -/
structure QuoteMessage where
  channelSeqNum : BitVec 32
  quoteId : BitVec 32
  quoteAction : BitVec 8
  quoteFlags : BitVec 8
  securityId : BitVec 32
  mpid : Alpha 4
  askPrice : BitVec 64
  askSizeUnsignedInteger4 : BitVec 32
  askQap : BitVec 8
  askTimeMilli : BitVec 64
  bidPrice : BitVec 64
  bidSizeUnsignedInteger4 : BitVec 32
  bidQap : BitVec 8
  bidTimeMilli : BitVec 64
  quoteReferenceId : BitVec 16
  extendedQuoteFlags : BitVec 8
  deriving DecidableEq, Repr

namespace QuoteMessage

def encode (message : QuoteMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 4 message.quoteId
    ++ (encodeUInt 1 message.quoteAction
    ++ (encodeUIntLE 1 message.quoteFlags
    ++ (encodeUInt 4 message.securityId
    ++ (Alpha.encode message.mpid
    ++ (encodeUInt 8 message.askPrice
    ++ (encodeUInt 4 message.askSizeUnsignedInteger4
    ++ (encodeUInt 1 message.askQap
    ++ (encodeUInt 8 message.askTimeMilli
    ++ (encodeUInt 8 message.bidPrice
    ++ (encodeUInt 4 message.bidSizeUnsignedInteger4
    ++ (encodeUInt 1 message.bidQap
    ++ (encodeUInt 8 message.bidTimeMilli
    ++ (encodeUInt 2 message.quoteReferenceId
    ++ (encodeUIntLE 1 message.extendedQuoteFlags)))))))))))))))

def decode (bytes : List UInt8) : Option (QuoteMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (quoteId, bytes) ← decodeUInt 4 bytes
  let (quoteAction, bytes) ← decodeUInt 1 bytes
  let (quoteFlags, bytes) ← decodeUIntLE 1 bytes
  let (securityId, bytes) ← decodeUInt 4 bytes
  let (mpid, bytes) ← Alpha.decode 4 bytes
  let (askPrice, bytes) ← decodeUInt 8 bytes
  let (askSizeUnsignedInteger4, bytes) ← decodeUInt 4 bytes
  let (askQap, bytes) ← decodeUInt 1 bytes
  let (askTimeMilli, bytes) ← decodeUInt 8 bytes
  let (bidPrice, bytes) ← decodeUInt 8 bytes
  let (bidSizeUnsignedInteger4, bytes) ← decodeUInt 4 bytes
  let (bidQap, bytes) ← decodeUInt 1 bytes
  let (bidTimeMilli, bytes) ← decodeUInt 8 bytes
  let (quoteReferenceId, bytes) ← decodeUInt 2 bytes
  let (extendedQuoteFlags, bytes) ← decodeUIntLE 1 bytes
  pure ({ channelSeqNum, quoteId, quoteAction, quoteFlags, securityId, mpid, askPrice, askSizeUnsignedInteger4, askQap, askTimeMilli, bidPrice, bidSizeUnsignedInteger4, bidQap, bidTimeMilli, quoteReferenceId, extendedQuoteFlags }, bytes)

@[simp] theorem encode_length (message : QuoteMessage) : (encode message).length = 63 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : QuoteMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : QuoteMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end QuoteMessage

/-- Quote Update Message: 33 bytes -/
structure QuoteUpdateMessage where
  channelSeqNum : BitVec 32
  quoteId : BitVec 32
  quoteFlags : BitVec 8
  price : BitVec 64
  sizeUnsignedInteger4 : BitVec 32
  qap : BitVec 8
  quoteTimeMilli : BitVec 64
  quoteReferenceId : BitVec 16
  extendedQuoteFlags : BitVec 8
  deriving DecidableEq, Repr

namespace QuoteUpdateMessage

def encode (message : QuoteUpdateMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 4 message.quoteId
    ++ (encodeUIntLE 1 message.quoteFlags
    ++ (encodeUInt 8 message.price
    ++ (encodeUInt 4 message.sizeUnsignedInteger4
    ++ (encodeUInt 1 message.qap
    ++ (encodeUInt 8 message.quoteTimeMilli
    ++ (encodeUInt 2 message.quoteReferenceId
    ++ (encodeUIntLE 1 message.extendedQuoteFlags))))))))

def decode (bytes : List UInt8) : Option (QuoteUpdateMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (quoteId, bytes) ← decodeUInt 4 bytes
  let (quoteFlags, bytes) ← decodeUIntLE 1 bytes
  let (price, bytes) ← decodeUInt 8 bytes
  let (sizeUnsignedInteger4, bytes) ← decodeUInt 4 bytes
  let (qap, bytes) ← decodeUInt 1 bytes
  let (quoteTimeMilli, bytes) ← decodeUInt 8 bytes
  let (quoteReferenceId, bytes) ← decodeUInt 2 bytes
  let (extendedQuoteFlags, bytes) ← decodeUIntLE 1 bytes
  pure ({ channelSeqNum, quoteId, quoteFlags, price, sizeUnsignedInteger4, qap, quoteTimeMilli, quoteReferenceId, extendedQuoteFlags }, bytes)

@[simp] theorem encode_length (message : QuoteUpdateMessage) : (encode message).length = 33 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : QuoteUpdateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : QuoteUpdateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end QuoteUpdateMessage

/-- Fractional Quote Message: 71 bytes -/
structure FractionalQuoteMessage where
  channelSeqNum : BitVec 32
  quoteId : BitVec 32
  quoteAction : BitVec 8
  quoteFlags : BitVec 8
  securityId : BitVec 32
  mpid : Alpha 4
  fractionalAskPrice : BitVec 64
  askSizeUnsignedInteger8 : BitVec 64
  askQap : BitVec 8
  askTimeMilli : BitVec 64
  fractionalBidPrice : BitVec 64
  bidSizeUnsignedInteger8 : BitVec 64
  bidQap : BitVec 8
  bidTimeMilli : BitVec 64
  quoteReferenceId : BitVec 16
  extendedQuoteFlags : BitVec 8
  deriving DecidableEq, Repr

namespace FractionalQuoteMessage

def encode (message : FractionalQuoteMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 4 message.quoteId
    ++ (encodeUInt 1 message.quoteAction
    ++ (encodeUIntLE 1 message.quoteFlags
    ++ (encodeUInt 4 message.securityId
    ++ (Alpha.encode message.mpid
    ++ (encodeUInt 8 message.fractionalAskPrice
    ++ (encodeUInt 8 message.askSizeUnsignedInteger8
    ++ (encodeUInt 1 message.askQap
    ++ (encodeUInt 8 message.askTimeMilli
    ++ (encodeUInt 8 message.fractionalBidPrice
    ++ (encodeUInt 8 message.bidSizeUnsignedInteger8
    ++ (encodeUInt 1 message.bidQap
    ++ (encodeUInt 8 message.bidTimeMilli
    ++ (encodeUInt 2 message.quoteReferenceId
    ++ (encodeUIntLE 1 message.extendedQuoteFlags)))))))))))))))

def decode (bytes : List UInt8) : Option (FractionalQuoteMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (quoteId, bytes) ← decodeUInt 4 bytes
  let (quoteAction, bytes) ← decodeUInt 1 bytes
  let (quoteFlags, bytes) ← decodeUIntLE 1 bytes
  let (securityId, bytes) ← decodeUInt 4 bytes
  let (mpid, bytes) ← Alpha.decode 4 bytes
  let (fractionalAskPrice, bytes) ← decodeUInt 8 bytes
  let (askSizeUnsignedInteger8, bytes) ← decodeUInt 8 bytes
  let (askQap, bytes) ← decodeUInt 1 bytes
  let (askTimeMilli, bytes) ← decodeUInt 8 bytes
  let (fractionalBidPrice, bytes) ← decodeUInt 8 bytes
  let (bidSizeUnsignedInteger8, bytes) ← decodeUInt 8 bytes
  let (bidQap, bytes) ← decodeUInt 1 bytes
  let (bidTimeMilli, bytes) ← decodeUInt 8 bytes
  let (quoteReferenceId, bytes) ← decodeUInt 2 bytes
  let (extendedQuoteFlags, bytes) ← decodeUIntLE 1 bytes
  pure ({ channelSeqNum, quoteId, quoteAction, quoteFlags, securityId, mpid, fractionalAskPrice, askSizeUnsignedInteger8, askQap, askTimeMilli, fractionalBidPrice, bidSizeUnsignedInteger8, bidQap, bidTimeMilli, quoteReferenceId, extendedQuoteFlags }, bytes)

@[simp] theorem encode_length (message : FractionalQuoteMessage) : (encode message).length = 71 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : FractionalQuoteMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : FractionalQuoteMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end FractionalQuoteMessage

/-- Fractional Quote Update Message: 37 bytes -/
structure FractionalQuoteUpdateMessage where
  channelSeqNum : BitVec 32
  quoteId : BitVec 32
  quoteFlags : BitVec 8
  fractionalPrice : BitVec 64
  sizeUnsignedInteger8 : BitVec 64
  qap : BitVec 8
  quoteTimeMilli : BitVec 64
  quoteReferenceId : BitVec 16
  extendedQuoteFlags : BitVec 8
  deriving DecidableEq, Repr

namespace FractionalQuoteUpdateMessage

def encode (message : FractionalQuoteUpdateMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (encodeUInt 4 message.quoteId
    ++ (encodeUIntLE 1 message.quoteFlags
    ++ (encodeUInt 8 message.fractionalPrice
    ++ (encodeUInt 8 message.sizeUnsignedInteger8
    ++ (encodeUInt 1 message.qap
    ++ (encodeUInt 8 message.quoteTimeMilli
    ++ (encodeUInt 2 message.quoteReferenceId
    ++ (encodeUIntLE 1 message.extendedQuoteFlags))))))))

def decode (bytes : List UInt8) : Option (FractionalQuoteUpdateMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (quoteId, bytes) ← decodeUInt 4 bytes
  let (quoteFlags, bytes) ← decodeUIntLE 1 bytes
  let (fractionalPrice, bytes) ← decodeUInt 8 bytes
  let (sizeUnsignedInteger8, bytes) ← decodeUInt 8 bytes
  let (qap, bytes) ← decodeUInt 1 bytes
  let (quoteTimeMilli, bytes) ← decodeUInt 8 bytes
  let (quoteReferenceId, bytes) ← decodeUInt 2 bytes
  let (extendedQuoteFlags, bytes) ← decodeUIntLE 1 bytes
  pure ({ channelSeqNum, quoteId, quoteFlags, fractionalPrice, sizeUnsignedInteger8, qap, quoteTimeMilli, quoteReferenceId, extendedQuoteFlags }, bytes)

@[simp] theorem encode_length (message : FractionalQuoteUpdateMessage) : (encode message).length = 37 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : FractionalQuoteUpdateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : FractionalQuoteUpdateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end FractionalQuoteUpdateMessage

/-- Fractional Security Message: 40 bytes -/
structure FractionalSecurityMessage where
  channelSeqNum : BitVec 32
  symbol : Alpha 10
  lastUpdateMilli : BitVec 64
  securityAction : BitVec 8
  assetClass : BitVec 8
  securityId : BitVec 32
  securityFlags : BitVec 8
  tier : BitVec 8
  reportingStatus : ReportingStatus
  securityStatus : SecurityStatus
  minNotionalValue : BitVec 32
  minQuoteSize : BitVec 32
  deriving DecidableEq, Repr

namespace FractionalSecurityMessage

def encode (message : FractionalSecurityMessage) : List UInt8 :=
  encodeUInt 4 message.channelSeqNum
    ++ (Alpha.encode message.symbol
    ++ (encodeUInt 8 message.lastUpdateMilli
    ++ (encodeUInt 1 message.securityAction
    ++ (encodeUInt 1 message.assetClass
    ++ (encodeUInt 4 message.securityId
    ++ (encodeUIntLE 1 message.securityFlags
    ++ (encodeUInt 1 message.tier
    ++ (ReportingStatus.encode message.reportingStatus
    ++ (SecurityStatus.encode message.securityStatus
    ++ (encodeUInt 4 message.minNotionalValue
    ++ (encodeUInt 4 message.minQuoteSize)))))))))))

def decode (bytes : List UInt8) : Option (FractionalSecurityMessage × List UInt8) := do
  let (channelSeqNum, bytes) ← decodeUInt 4 bytes
  let (symbol, bytes) ← Alpha.decode 10 bytes
  let (lastUpdateMilli, bytes) ← decodeUInt 8 bytes
  let (securityAction, bytes) ← decodeUInt 1 bytes
  let (assetClass, bytes) ← decodeUInt 1 bytes
  let (securityId, bytes) ← decodeUInt 4 bytes
  let (securityFlags, bytes) ← decodeUIntLE 1 bytes
  let (tier, bytes) ← decodeUInt 1 bytes
  let (reportingStatus, bytes) ← ReportingStatus.decode bytes
  let (securityStatus, bytes) ← SecurityStatus.decode bytes
  let (minNotionalValue, bytes) ← decodeUInt 4 bytes
  let (minQuoteSize, bytes) ← decodeUInt 4 bytes
  pure ({ channelSeqNum, symbol, lastUpdateMilli, securityAction, assetClass, securityId, securityFlags, tier, reportingStatus, securityStatus, minNotionalValue, minQuoteSize }, bytes)

@[simp] theorem encode_length (message : FractionalSecurityMessage) : (encode message).length = 40 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, ReportingStatus.encode_length, SecurityStatus.encode_length]

theorem encode_length_pos (message : FractionalSecurityMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : FractionalSecurityMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ReportingStatus.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SecurityStatus.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end FractionalSecurityMessage

/-- Any Payload, selected by Message Type -/
inductive Payload where
  | startOfSpinMessage (message : StartOfSpinMessage) -- 11
  | endOfSpinMessage (message : EndOfSpinMessage) -- 12
  | marketOpenMessage (message : MarketOpenMessage) -- 13
  | marketCloseMessage (message : MarketCloseMessage) -- 14
  | securityMessage (message : SecurityMessage) -- 9
  | quoteMessage (message : QuoteMessage) -- 1
  | quoteUpdateMessage (message : QuoteUpdateMessage) -- 2
  | fractionalQuoteMessage (message : FractionalQuoteMessage) -- 19
  | fractionalQuoteUpdateMessage (message : FractionalQuoteUpdateMessage) -- 20
  | fractionalSecurityMessage (message : FractionalSecurityMessage) -- 23
  deriving DecidableEq, Repr

namespace Payload

/-- The Message Type each message is sent under -/
def tag : Payload → BitVec 8
  | .startOfSpinMessage _ => 11
  | .endOfSpinMessage _ => 12
  | .marketOpenMessage _ => 13
  | .marketCloseMessage _ => 14
  | .securityMessage _ => 9
  | .quoteMessage _ => 1
  | .quoteUpdateMessage _ => 2
  | .fractionalQuoteMessage _ => 19
  | .fractionalQuoteUpdateMessage _ => 20
  | .fractionalSecurityMessage _ => 23

def encode : Payload → List UInt8
  | .startOfSpinMessage message => StartOfSpinMessage.encode message
  | .endOfSpinMessage message => EndOfSpinMessage.encode message
  | .marketOpenMessage message => MarketOpenMessage.encode message
  | .marketCloseMessage message => MarketCloseMessage.encode message
  | .securityMessage message => SecurityMessage.encode message
  | .quoteMessage message => QuoteMessage.encode message
  | .quoteUpdateMessage message => QuoteUpdateMessage.encode message
  | .fractionalQuoteMessage message => FractionalQuoteMessage.encode message
  | .fractionalQuoteUpdateMessage message => FractionalQuoteUpdateMessage.encode message
  | .fractionalSecurityMessage message => FractionalSecurityMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 71 := by
  cases message with
  | startOfSpinMessage inner =>
    simp only [encode, StartOfSpinMessage.encode_length]
    omega
  | endOfSpinMessage inner =>
    simp only [encode, EndOfSpinMessage.encode_length]
    omega
  | marketOpenMessage inner =>
    simp only [encode, MarketOpenMessage.encode_length]
    omega
  | marketCloseMessage inner =>
    simp only [encode, MarketCloseMessage.encode_length]
    omega
  | securityMessage inner =>
    simp only [encode, SecurityMessage.encode_length]
    omega
  | quoteMessage inner =>
    simp only [encode, QuoteMessage.encode_length]
    omega
  | quoteUpdateMessage inner =>
    simp only [encode, QuoteUpdateMessage.encode_length]
    omega
  | fractionalQuoteMessage inner =>
    simp only [encode, FractionalQuoteMessage.encode_length]
    omega
  | fractionalQuoteUpdateMessage inner =>
    simp only [encode, FractionalQuoteUpdateMessage.encode_length]
    omega
  | fractionalSecurityMessage inner =>
    simp only [encode, FractionalSecurityMessage.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 11 then (StartOfSpinMessage.decode bytes).map fun (message, rest) => (.startOfSpinMessage message, rest)
  else if tag = 12 then (EndOfSpinMessage.decode bytes).map fun (message, rest) => (.endOfSpinMessage message, rest)
  else if tag = 13 then (MarketOpenMessage.decode bytes).map fun (message, rest) => (.marketOpenMessage message, rest)
  else if tag = 14 then (MarketCloseMessage.decode bytes).map fun (message, rest) => (.marketCloseMessage message, rest)
  else if tag = 9 then (SecurityMessage.decode bytes).map fun (message, rest) => (.securityMessage message, rest)
  else if tag = 1 then (QuoteMessage.decode bytes).map fun (message, rest) => (.quoteMessage message, rest)
  else if tag = 2 then (QuoteUpdateMessage.decode bytes).map fun (message, rest) => (.quoteUpdateMessage message, rest)
  else if tag = 19 then (FractionalQuoteMessage.decode bytes).map fun (message, rest) => (.fractionalQuoteMessage message, rest)
  else if tag = 20 then (FractionalQuoteUpdateMessage.decode bytes).map fun (message, rest) => (.fractionalQuoteUpdateMessage message, rest)
  else if tag = 23 then (FractionalSecurityMessage.decode bytes).map fun (message, rest) => (.fractionalSecurityMessage message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Message -/
structure Message where
  payload : Payload
  deriving DecidableEq, Repr

namespace Message

def encodeBody (message : Message) : List UInt8 :=
  encodeUInt 1 (Payload.tag message.payload)
    ++ (Payload.encode message.payload)

def decodeBody (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (messageType, bytes) ← decodeUInt 1 bytes
  let (payload, bytes) ← Payload.decode messageType bytes
  pure ({ payload }, bytes)

theorem decodeBody_encodeBody (message : Message) (rest : List UInt8) :
    decodeBody (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Payload.decode_encode, some_bind]
  rfl

/-- Every body fits the length prefix -/
theorem encodeBody_length_lt (message : Message) : (encodeBody message).length + 2 < 256 ^ 2 := by
  unfold encodeBody
  cases message.payload with
  | startOfSpinMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, StartOfSpinMessage.encode_length]
    omega
  | endOfSpinMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, EndOfSpinMessage.encode_length]
    omega
  | marketOpenMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, MarketOpenMessage.encode_length]
    omega
  | marketCloseMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, MarketCloseMessage.encode_length]
    omega
  | securityMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, SecurityMessage.encode_length]
    omega
  | quoteMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, QuoteMessage.encode_length]
    omega
  | quoteUpdateMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, QuoteUpdateMessage.encode_length]
    omega
  | fractionalQuoteMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, FractionalQuoteMessage.encode_length]
    omega
  | fractionalQuoteUpdateMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, FractionalQuoteUpdateMessage.encode_length]
    omega
  | fractionalSecurityMessage inner =>
    simp only [Payload.encode, List.length_append, encodeUInt_length, FractionalSecurityMessage.encode_length]
    omega

/-- Size rule: Message Size counts the bytes after it plus 2, so it is written from the body and checked on decode -/
def encode : Message → List UInt8 :=
  encodeFramed 2 2 encodeBody

def decode : List UInt8 → Option (Message × List UInt8) :=
  decodeFramed 2 2 decodeBody

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) :=
  decodeFramed_encodeFramed 2 2 encodeBody decodeBody message (decodeBody_encodeBody message) (encodeBody_length_lt message) rest

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  unfold encode
  rw [encodeFramed_length]
  omega

end Message

/-- Packet -/
structure Packet where
  packetSize : BitVec 16
  seqNum : BitVec 32
  packetFlag : BitVec 8
  packetMilli : BitVec 32
  message : Bounded 1 Message
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  encodeUInt 2 message.packetSize
    ++ (encodeUInt 4 message.seqNum
    ++ (encodeUIntLE 1 message.packetFlag
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.message.val.length)
    ++ (encodeUInt 4 message.packetMilli
    ++ (encodeMany Message.encode message.message.val)))))

def decode (bytes : List UInt8) : Option (Packet × List UInt8) := do
  let (packetSize, bytes) ← decodeUInt 2 bytes
  let (seqNum, bytes) ← decodeUInt 4 bytes
  let (packetFlag, bytes) ← decodeUIntLE 1 bytes
  let (messageCount, bytes) ← decodeUInt 1 bytes
  let (packetMilli, bytes) ← decodeUInt 4 bytes
  let (message_, bytes) ← decodeMany Message.decode messageCount.toNat bytes
  if fits_message : message_.length < 256 ^ 1 then
    pure ({ packetSize, seqNum, packetFlag, packetMilli, message := ⟨message_, fits_message⟩ }, bytes)
  else none

theorem encode_length_pos (message : Packet) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

@[simp] theorem decode_encode (message : Packet) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Message.encode Message.decode Message.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.message.length_lt]
  rfl

end Packet

end Omi.OtcmarketsLinkatsQuotebookglobalotcLinkV413
