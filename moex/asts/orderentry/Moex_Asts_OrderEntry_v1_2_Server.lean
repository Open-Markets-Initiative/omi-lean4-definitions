import Wire

/-!
# Moscow Exchange ASTS Order Entry v1.2

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Server Message is not framed: its size rule is not the length plus a constant the frame proof
covers

License: MIT No Attribution
-/

namespace Omi.MoexAstsOrderentryTwimeV12Server

/-- Exec Type: one byte code -/
def ExecType.codes : List UInt8 :=
  [0x30, 0x34, 0x35, 0x36, 0x46, 0x4C, 0x48]

inductive ExecType where
  | new -- New
  | cancel -- Cancel
  | replace -- Replace
  | pCancel -- P Cancel
  | trade -- Trade
  | pmTrade -- Pm Trade
  | pmTradeC -- Pm Trade C
  | unlisted (byte : { byte : UInt8 // byte ∉ ExecType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ExecType

def toByte : ExecType → UInt8
  | .new => 0x30
  | .cancel => 0x34
  | .replace => 0x35
  | .pCancel => 0x36
  | .trade => 0x46
  | .pmTrade => 0x4C
  | .pmTradeC => 0x48
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ExecType :=
  if byte = 0x30 then .new
  else if byte = 0x34 then .cancel
  else if byte = 0x35 then .replace
  else if byte = 0x36 then .pCancel
  else if byte = 0x46 then .trade
  else if byte = 0x4C then .pmTrade
  else .pmTradeC

def ofByte (byte : UInt8) : ExecType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ExecType) : ofByte value.toByte = value := by
  cases value with
  | new => decide
  | cancel => decide
  | replace => decide
  | pCancel => decide
  | trade => decide
  | pmTrade => decide
  | pmTradeC => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ExecType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ExecType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ExecType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ExecType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ExecType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ExecType

/-- Ord Type: one byte code -/
def OrdType.codes : List UInt8 :=
  [0x31, 0x32, 0x42]

inductive OrdType where
  | market -- Market
  | limit -- Limit
  | closingPeriod -- Closing Period
  | unlisted (byte : { byte : UInt8 // byte ∉ OrdType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace OrdType

def toByte : OrdType → UInt8
  | .market => 0x31
  | .limit => 0x32
  | .closingPeriod => 0x42
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : OrdType :=
  if byte = 0x31 then .market
  else if byte = 0x32 then .limit
  else .closingPeriod

def ofByte (byte : UInt8) : OrdType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : OrdType) : ofByte value.toByte = value := by
  cases value with
  | market => decide
  | limit => decide
  | closingPeriod => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : OrdType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (OrdType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : OrdType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : OrdType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : OrdType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end OrdType

/-- Trade Thru Time: one byte code -/
def TradeThruTime.codes : List UInt8 :=
  [0x43, 0x54]

inductive TradeThruTime where
  | closingAuction -- Closing Auction
  | activationTime -- Activation Time
  | unlisted (byte : { byte : UInt8 // byte ∉ TradeThruTime.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TradeThruTime

def toByte : TradeThruTime → UInt8
  | .closingAuction => 0x43
  | .activationTime => 0x54
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TradeThruTime :=
  if byte = 0x43 then .closingAuction
  else .activationTime

def ofByte (byte : UInt8) : TradeThruTime :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TradeThruTime) : ofByte value.toByte = value := by
  cases value with
  | closingAuction => decide
  | activationTime => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TradeThruTime) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TradeThruTime × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TradeThruTime) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TradeThruTime) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TradeThruTime) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TradeThruTime

/-- Liquidity Type: one byte code -/
def LiquidityType.codes : List UInt8 :=
  [0x45, 0x49]

inductive LiquidityType where
  | quote -- Quote
  | internal -- Internal
  | unlisted (byte : { byte : UInt8 // byte ∉ LiquidityType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace LiquidityType

def toByte : LiquidityType → UInt8
  | .quote => 0x45
  | .internal => 0x49
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : LiquidityType :=
  if byte = 0x45 then .quote
  else .internal

def ofByte (byte : UInt8) : LiquidityType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : LiquidityType) : ofByte value.toByte = value := by
  cases value with
  | quote => decide
  | internal => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : LiquidityType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (LiquidityType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : LiquidityType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : LiquidityType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : LiquidityType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end LiquidityType

/-- Compliance Id: one byte code -/
def ComplianceId.codes : List UInt8 :=
  [0x41, 0x52, 0x53, 0x44, 0x4D]

inductive ComplianceId where
  | autoFollowingAlgorithm -- Auto Following Algorithm
  | algorithmicCode -- Algorithmic Code
  | stopLossTakeProfit -- Stop Loss Take Profit
  | positionClosingMarginCall -- Position Closing Margin Call
  | manualEntry -- Manual Entry
  | unlisted (byte : { byte : UInt8 // byte ∉ ComplianceId.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ComplianceId

def toByte : ComplianceId → UInt8
  | .autoFollowingAlgorithm => 0x41
  | .algorithmicCode => 0x52
  | .stopLossTakeProfit => 0x53
  | .positionClosingMarginCall => 0x44
  | .manualEntry => 0x4D
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ComplianceId :=
  if byte = 0x41 then .autoFollowingAlgorithm
  else if byte = 0x52 then .algorithmicCode
  else if byte = 0x53 then .stopLossTakeProfit
  else if byte = 0x44 then .positionClosingMarginCall
  else .manualEntry

def ofByte (byte : UInt8) : ComplianceId :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ComplianceId) : ofByte value.toByte = value := by
  cases value with
  | autoFollowingAlgorithm => decide
  | algorithmicCode => decide
  | stopLossTakeProfit => decide
  | positionClosingMarginCall => decide
  | manualEntry => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ComplianceId) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ComplianceId × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ComplianceId) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ComplianceId) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ComplianceId) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ComplianceId

/-- Sequence Message: 16 bytes -/
structure SequenceMessage where
  sendingTime : BitVec 64
  nextSeqNoOptional : BitVec 64
  deriving DecidableEq, Repr

namespace SequenceMessage

def encode (message : SequenceMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.nextSeqNoOptional)

def decode (bytes : List UInt8) : Option (SequenceMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (nextSeqNoOptional, bytes) ← decodeUIntLE 8 bytes
  pure ({ sendingTime, nextSeqNoOptional }, bytes)

@[simp] theorem encode_length (message : SequenceMessage) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : SequenceMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SequenceMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end SequenceMessage

/-- Retransmission Message: 28 bytes -/
structure RetransmissionMessage where
  sendingTime : BitVec 64
  requestTimestamp : BitVec 64
  nextSeqNo : BitVec 64
  count : BitVec 32
  deriving DecidableEq, Repr

namespace RetransmissionMessage

def encode (message : RetransmissionMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.requestTimestamp
    ++ (encodeUIntLE 8 message.nextSeqNo
    ++ (encodeUIntLE 4 message.count)))

def decode (bytes : List UInt8) : Option (RetransmissionMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (requestTimestamp, bytes) ← decodeUIntLE 8 bytes
  let (nextSeqNo, bytes) ← decodeUIntLE 8 bytes
  let (count, bytes) ← decodeUIntLE 4 bytes
  pure ({ sendingTime, requestTimestamp, nextSeqNo, count }, bytes)

@[simp] theorem encode_length (message : RetransmissionMessage) : (encode message).length = 28 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : RetransmissionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : RetransmissionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end RetransmissionMessage

/-- Terminate Message: 9 bytes -/
structure TerminateMessage where
  sendingTime : BitVec 64
  terminationCode : BitVec 8
  deriving DecidableEq, Repr

namespace TerminateMessage

def encode (message : TerminateMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUInt 1 message.terminationCode)

def decode (bytes : List UInt8) : Option (TerminateMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (terminationCode, bytes) ← decodeUInt 1 bytes
  pure ({ sendingTime, terminationCode }, bytes)

@[simp] theorem encode_length (message : TerminateMessage) : (encode message).length = 9 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : TerminateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TerminateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end TerminateMessage

/-- Session Reject Message: 21 bytes -/
structure SessionRejectMessage where
  sendingTime : BitVec 64
  clOrdId : BitVec 64
  refTagId : BitVec 32
  sessionRejectReason : BitVec 8
  deriving DecidableEq, Repr

namespace SessionRejectMessage

def encode (message : SessionRejectMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUIntLE 4 message.refTagId
    ++ (encodeUInt 1 message.sessionRejectReason)))

def decode (bytes : List UInt8) : Option (SessionRejectMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (refTagId, bytes) ← decodeUIntLE 4 bytes
  let (sessionRejectReason, bytes) ← decodeUInt 1 bytes
  pure ({ sendingTime, clOrdId, refTagId, sessionRejectReason }, bytes)

@[simp] theorem encode_length (message : SessionRejectMessage) : (encode message).length = 21 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : SessionRejectMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SessionRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SessionRejectMessage

/-- Establishment Ack Message: 34 bytes -/
structure EstablishmentAckMessage where
  sendingTime : BitVec 64
  timeStamp : BitVec 64
  requestTime : BitVec 64
  nextSeqNo : BitVec 64
  keepAliveInterval : BitVec 16
  deriving DecidableEq, Repr

namespace EstablishmentAckMessage

def encode (message : EstablishmentAckMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.timeStamp
    ++ (encodeUIntLE 8 message.requestTime
    ++ (encodeUIntLE 8 message.nextSeqNo
    ++ (encodeUIntLE 2 message.keepAliveInterval))))

def decode (bytes : List UInt8) : Option (EstablishmentAckMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (timeStamp, bytes) ← decodeUIntLE 8 bytes
  let (requestTime, bytes) ← decodeUIntLE 8 bytes
  let (nextSeqNo, bytes) ← decodeUIntLE 8 bytes
  let (keepAliveInterval, bytes) ← decodeUIntLE 2 bytes
  pure ({ sendingTime, timeStamp, requestTime, nextSeqNo, keepAliveInterval }, bytes)

@[simp] theorem encode_length (message : EstablishmentAckMessage) : (encode message).length = 34 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : EstablishmentAckMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EstablishmentAckMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end EstablishmentAckMessage

/-- Establishment Reject Message: 26 bytes -/
structure EstablishmentRejectMessage where
  sendingTime : BitVec 64
  timeStamp : BitVec 64
  requestTime : BitVec 64
  establishmentRejectCode : BitVec 16
  deriving DecidableEq, Repr

namespace EstablishmentRejectMessage

def encode (message : EstablishmentRejectMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.timeStamp
    ++ (encodeUIntLE 8 message.requestTime
    ++ (encodeUIntLE 2 message.establishmentRejectCode)))

def decode (bytes : List UInt8) : Option (EstablishmentRejectMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (timeStamp, bytes) ← decodeUIntLE 8 bytes
  let (requestTime, bytes) ← decodeUIntLE 8 bytes
  let (establishmentRejectCode, bytes) ← decodeUIntLE 2 bytes
  pure ({ sendingTime, timeStamp, requestTime, establishmentRejectCode }, bytes)

@[simp] theorem encode_length (message : EstablishmentRejectMessage) : (encode message).length = 26 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : EstablishmentRejectMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EstablishmentRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end EstablishmentRejectMessage

/-- Change Password Ack Message: 32 bytes -/
structure ChangePasswordAckMessage where
  sendingTime : BitVec 64
  timeStamp : BitVec 64
  requestTime : BitVec 64
  password : Alpha 8
  deriving DecidableEq, Repr

namespace ChangePasswordAckMessage

def encode (message : ChangePasswordAckMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.timeStamp
    ++ (encodeUIntLE 8 message.requestTime
    ++ (Alpha.encode message.password)))

def decode (bytes : List UInt8) : Option (ChangePasswordAckMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (timeStamp, bytes) ← decodeUIntLE 8 bytes
  let (requestTime, bytes) ← decodeUIntLE 8 bytes
  let (password, bytes) ← Alpha.decode 8 bytes
  pure ({ sendingTime, timeStamp, requestTime, password }, bytes)

@[simp] theorem encode_length (message : ChangePasswordAckMessage) : (encode message).length = 32 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : ChangePasswordAckMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ChangePasswordAckMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ChangePasswordAckMessage

/-- Change Password Reject Message: 26 bytes -/
structure ChangePasswordRejectMessage where
  sendingTime : BitVec 64
  timeStamp : BitVec 64
  requestTime : BitVec 64
  rejReason : BitVec 16
  deriving DecidableEq, Repr

namespace ChangePasswordRejectMessage

def encode (message : ChangePasswordRejectMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.timeStamp
    ++ (encodeUIntLE 8 message.requestTime
    ++ (encodeUIntLE 2 message.rejReason)))

def decode (bytes : List UInt8) : Option (ChangePasswordRejectMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (timeStamp, bytes) ← decodeUIntLE 8 bytes
  let (requestTime, bytes) ← decodeUIntLE 8 bytes
  let (rejReason, bytes) ← decodeUIntLE 2 bytes
  pure ({ sendingTime, timeStamp, requestTime, rejReason }, bytes)

@[simp] theorem encode_length (message : ChangePasswordRejectMessage) : (encode message).length = 26 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : ChangePasswordRejectMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ChangePasswordRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ChangePasswordRejectMessage

/-- Business Message Reject Message: 38 bytes -/
structure BusinessMessageRejectMessage where
  sendingTime : BitVec 64
  timeStamp : BitVec 64
  requestTime : BitVec 64
  clOrdId : BitVec 64
  msgSeqNum : BitVec 32
  ordRejReason : BitVec 16
  deriving DecidableEq, Repr

namespace BusinessMessageRejectMessage

def encode (message : BusinessMessageRejectMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.timeStamp
    ++ (encodeUIntLE 8 message.requestTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUIntLE 4 message.msgSeqNum
    ++ (encodeUIntLE 2 message.ordRejReason)))))

def decode (bytes : List UInt8) : Option (BusinessMessageRejectMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (timeStamp, bytes) ← decodeUIntLE 8 bytes
  let (requestTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (msgSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (ordRejReason, bytes) ← decodeUIntLE 2 bytes
  pure ({ sendingTime, timeStamp, requestTime, clOrdId, msgSeqNum, ordRejReason }, bytes)

@[simp] theorem encode_length (message : BusinessMessageRejectMessage) : (encode message).length = 38 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : BusinessMessageRejectMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BusinessMessageRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end BusinessMessageRejectMessage

/-- Execution Report Message: 241 bytes -/
structure ExecutionReportMessage where
  sendingTime : BitVec 64
  timeStamp : BitVec 64
  requestTime : BitVec 64
  clOrdId : BitVec 64
  effectiveTime : BitVec 64
  orderId : BitVec 64
  origOrderId : BitVec 64
  mdEntryId : BitVec 64
  origClOrdId : BitVec 64
  trdMatchId : BitVec 64
  price : BitVec 64
  orderQty : BitVec 64
  maxFloor : BitVec 64
  cashOrderQty : BitVec 64
  lastPx : BitVec 64
  lastQty : BitVec 64
  leavesQty : BitVec 64
  cxlQty : BitVec 64
  preMatchedCumQty : BitVec 64
  msgSeqNum : BitVec 32
  ordCancelReason : BitVec 8
  execType : ExecType
  ordStatus : BitVec 8
  stipulationValue : BitVec 8
  side : BitVec 8
  ordType : OrdType
  maxPriceLevels : BitVec 8
  timeInForce : BitVec 8
  orderRestriction : BitVec 8
  tradeThruTime : TradeThruTime
  liquidityType : LiquidityType
  lastLiquidityInd : BitVec 8
  account : Alpha 12
  secondaryClOrdId : Alpha 12
  clientCode : Alpha 12
  board : Alpha 4
  symbol : Alpha 12
  brokerRef : Alpha 20
  complianceId : ComplianceId
  deriving DecidableEq, Repr

namespace ExecutionReportMessage

def encode (message : ExecutionReportMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.timeStamp
    ++ (encodeUIntLE 8 message.requestTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUIntLE 8 message.effectiveTime
    ++ (encodeUIntLE 8 message.orderId
    ++ (encodeUIntLE 8 message.origOrderId
    ++ (encodeUIntLE 8 message.mdEntryId
    ++ (encodeUIntLE 8 message.origClOrdId
    ++ (encodeUIntLE 8 message.trdMatchId
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 8 message.orderQty
    ++ (encodeUIntLE 8 message.maxFloor
    ++ (encodeUIntLE 8 message.cashOrderQty
    ++ (encodeUIntLE 8 message.lastPx
    ++ (encodeUIntLE 8 message.lastQty
    ++ (encodeUIntLE 8 message.leavesQty
    ++ (encodeUIntLE 8 message.cxlQty
    ++ (encodeUIntLE 8 message.preMatchedCumQty
    ++ (encodeUIntLE 4 message.msgSeqNum
    ++ (encodeUInt 1 message.ordCancelReason
    ++ (ExecType.encode message.execType
    ++ (encodeUInt 1 message.ordStatus
    ++ (encodeUInt 1 message.stipulationValue
    ++ (encodeUInt 1 message.side
    ++ (OrdType.encode message.ordType
    ++ (encodeUInt 1 message.maxPriceLevels
    ++ (encodeUInt 1 message.timeInForce
    ++ (encodeUInt 1 message.orderRestriction
    ++ (TradeThruTime.encode message.tradeThruTime
    ++ (LiquidityType.encode message.liquidityType
    ++ (encodeUInt 1 message.lastLiquidityInd
    ++ (Alpha.encode message.account
    ++ (Alpha.encode message.secondaryClOrdId
    ++ (Alpha.encode message.clientCode
    ++ (Alpha.encode message.board
    ++ (Alpha.encode message.symbol
    ++ (Alpha.encode message.brokerRef
    ++ (ComplianceId.encode message.complianceId))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (ExecutionReportMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (timeStamp, bytes) ← decodeUIntLE 8 bytes
  let (requestTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (effectiveTime, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (origOrderId, bytes) ← decodeUIntLE 8 bytes
  let (mdEntryId, bytes) ← decodeUIntLE 8 bytes
  let (origClOrdId, bytes) ← decodeUIntLE 8 bytes
  let (trdMatchId, bytes) ← decodeUIntLE 8 bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (orderQty, bytes) ← decodeUIntLE 8 bytes
  let (maxFloor, bytes) ← decodeUIntLE 8 bytes
  let (cashOrderQty, bytes) ← decodeUIntLE 8 bytes
  let (lastPx, bytes) ← decodeUIntLE 8 bytes
  let (lastQty, bytes) ← decodeUIntLE 8 bytes
  let (leavesQty, bytes) ← decodeUIntLE 8 bytes
  let (cxlQty, bytes) ← decodeUIntLE 8 bytes
  let (preMatchedCumQty, bytes) ← decodeUIntLE 8 bytes
  let (msgSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (ordCancelReason, bytes) ← decodeUInt 1 bytes
  let (execType, bytes) ← ExecType.decode bytes
  let (ordStatus, bytes) ← decodeUInt 1 bytes
  let (stipulationValue, bytes) ← decodeUInt 1 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (ordType, bytes) ← OrdType.decode bytes
  let (maxPriceLevels, bytes) ← decodeUInt 1 bytes
  let (timeInForce, bytes) ← decodeUInt 1 bytes
  let (orderRestriction, bytes) ← decodeUInt 1 bytes
  let (tradeThruTime, bytes) ← TradeThruTime.decode bytes
  let (liquidityType, bytes) ← LiquidityType.decode bytes
  let (lastLiquidityInd, bytes) ← decodeUInt 1 bytes
  let (account, bytes) ← Alpha.decode 12 bytes
  let (secondaryClOrdId, bytes) ← Alpha.decode 12 bytes
  let (clientCode, bytes) ← Alpha.decode 12 bytes
  let (board, bytes) ← Alpha.decode 4 bytes
  let (symbol, bytes) ← Alpha.decode 12 bytes
  let (brokerRef, bytes) ← Alpha.decode 20 bytes
  let (complianceId, bytes) ← ComplianceId.decode bytes
  pure ({ sendingTime, timeStamp, requestTime, clOrdId, effectiveTime, orderId, origOrderId, mdEntryId, origClOrdId, trdMatchId, price, orderQty, maxFloor, cashOrderQty, lastPx, lastQty, leavesQty, cxlQty, preMatchedCumQty, msgSeqNum, ordCancelReason, execType, ordStatus, stipulationValue, side, ordType, maxPriceLevels, timeInForce, orderRestriction, tradeThruTime, liquidityType, lastLiquidityInd, account, secondaryClOrdId, clientCode, board, symbol, brokerRef, complianceId }, bytes)

@[simp] theorem encode_length (message : ExecutionReportMessage) : (encode message).length = 241 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, ExecType.encode_length, OrdType.encode_length, TradeThruTime.encode_length, LiquidityType.encode_length, Alpha.encode_length, ComplianceId.encode_length]

theorem encode_length_pos (message : ExecutionReportMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : ExecutionReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ExecType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, OrdType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, TradeThruTime.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, LiquidityType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [ComplianceId.decode_encode, some_bind]
  rfl

end ExecutionReportMessage

/-- Order Mass Cancel Report Message: 44 bytes -/
structure OrderMassCancelReportMessage where
  sendingTime : BitVec 64
  timeStamp : BitVec 64
  requestTime : BitVec 64
  clOrdId : BitVec 64
  totalAffectedOrders : BitVec 64
  msgSeqNum : BitVec 32
  deriving DecidableEq, Repr

namespace OrderMassCancelReportMessage

def encode (message : OrderMassCancelReportMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.timeStamp
    ++ (encodeUIntLE 8 message.requestTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUIntLE 8 message.totalAffectedOrders
    ++ (encodeUIntLE 4 message.msgSeqNum)))))

def decode (bytes : List UInt8) : Option (OrderMassCancelReportMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (timeStamp, bytes) ← decodeUIntLE 8 bytes
  let (requestTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (totalAffectedOrders, bytes) ← decodeUIntLE 8 bytes
  let (msgSeqNum, bytes) ← decodeUIntLE 4 bytes
  pure ({ sendingTime, timeStamp, requestTime, clOrdId, totalAffectedOrders, msgSeqNum }, bytes)

@[simp] theorem encode_length (message : OrderMassCancelReportMessage) : (encode message).length = 44 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : OrderMassCancelReportMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderMassCancelReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end OrderMassCancelReportMessage

/-- Any Server Payload, selected by Template Id -/
inductive ServerPayload where
  | sequenceMessage (message : SequenceMessage) -- 1
  | retransmissionMessage (message : RetransmissionMessage) -- 3
  | terminateMessage (message : TerminateMessage) -- 4
  | sessionRejectMessage (message : SessionRejectMessage) -- 5
  | establishmentAckMessage (message : EstablishmentAckMessage) -- 7
  | establishmentRejectMessage (message : EstablishmentRejectMessage) -- 8
  | changePasswordAckMessage (message : ChangePasswordAckMessage) -- 10
  | changePasswordRejectMessage (message : ChangePasswordRejectMessage) -- 11
  | businessMessageRejectMessage (message : BusinessMessageRejectMessage) -- 12
  | executionReportMessage (message : ExecutionReportMessage) -- 17
  | orderMassCancelReportMessage (message : OrderMassCancelReportMessage) -- 18
  deriving DecidableEq, Repr

namespace ServerPayload

/-- The Template Id each message is sent under -/
def tag : ServerPayload → BitVec 16
  | .sequenceMessage _ => 1
  | .retransmissionMessage _ => 3
  | .terminateMessage _ => 4
  | .sessionRejectMessage _ => 5
  | .establishmentAckMessage _ => 7
  | .establishmentRejectMessage _ => 8
  | .changePasswordAckMessage _ => 10
  | .changePasswordRejectMessage _ => 11
  | .businessMessageRejectMessage _ => 12
  | .executionReportMessage _ => 17
  | .orderMassCancelReportMessage _ => 18

def encode : ServerPayload → List UInt8
  | .sequenceMessage message => SequenceMessage.encode message
  | .retransmissionMessage message => RetransmissionMessage.encode message
  | .terminateMessage message => TerminateMessage.encode message
  | .sessionRejectMessage message => SessionRejectMessage.encode message
  | .establishmentAckMessage message => EstablishmentAckMessage.encode message
  | .establishmentRejectMessage message => EstablishmentRejectMessage.encode message
  | .changePasswordAckMessage message => ChangePasswordAckMessage.encode message
  | .changePasswordRejectMessage message => ChangePasswordRejectMessage.encode message
  | .businessMessageRejectMessage message => BusinessMessageRejectMessage.encode message
  | .executionReportMessage message => ExecutionReportMessage.encode message
  | .orderMassCancelReportMessage message => OrderMassCancelReportMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : ServerPayload) : (encode message).length ≤ 241 := by
  cases message with
  | sequenceMessage inner =>
    simp only [encode, SequenceMessage.encode_length]
    omega
  | retransmissionMessage inner =>
    simp only [encode, RetransmissionMessage.encode_length]
    omega
  | terminateMessage inner =>
    simp only [encode, TerminateMessage.encode_length]
    omega
  | sessionRejectMessage inner =>
    simp only [encode, SessionRejectMessage.encode_length]
    omega
  | establishmentAckMessage inner =>
    simp only [encode, EstablishmentAckMessage.encode_length]
    omega
  | establishmentRejectMessage inner =>
    simp only [encode, EstablishmentRejectMessage.encode_length]
    omega
  | changePasswordAckMessage inner =>
    simp only [encode, ChangePasswordAckMessage.encode_length]
    omega
  | changePasswordRejectMessage inner =>
    simp only [encode, ChangePasswordRejectMessage.encode_length]
    omega
  | businessMessageRejectMessage inner =>
    simp only [encode, BusinessMessageRejectMessage.encode_length]
    omega
  | executionReportMessage inner =>
    simp only [encode, ExecutionReportMessage.encode_length]
    omega
  | orderMassCancelReportMessage inner =>
    simp only [encode, OrderMassCancelReportMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (ServerPayload × List UInt8) :=
  if tag = 1 then (SequenceMessage.decode bytes).map fun (message, rest) => (.sequenceMessage message, rest)
  else if tag = 3 then (RetransmissionMessage.decode bytes).map fun (message, rest) => (.retransmissionMessage message, rest)
  else if tag = 4 then (TerminateMessage.decode bytes).map fun (message, rest) => (.terminateMessage message, rest)
  else if tag = 5 then (SessionRejectMessage.decode bytes).map fun (message, rest) => (.sessionRejectMessage message, rest)
  else if tag = 7 then (EstablishmentAckMessage.decode bytes).map fun (message, rest) => (.establishmentAckMessage message, rest)
  else if tag = 8 then (EstablishmentRejectMessage.decode bytes).map fun (message, rest) => (.establishmentRejectMessage message, rest)
  else if tag = 10 then (ChangePasswordAckMessage.decode bytes).map fun (message, rest) => (.changePasswordAckMessage message, rest)
  else if tag = 11 then (ChangePasswordRejectMessage.decode bytes).map fun (message, rest) => (.changePasswordRejectMessage message, rest)
  else if tag = 12 then (BusinessMessageRejectMessage.decode bytes).map fun (message, rest) => (.businessMessageRejectMessage message, rest)
  else if tag = 17 then (ExecutionReportMessage.decode bytes).map fun (message, rest) => (.executionReportMessage message, rest)
  else if tag = 18 then (OrderMassCancelReportMessage.decode bytes).map fun (message, rest) => (.orderMassCancelReportMessage message, rest)
  else none

@[simp] theorem decode_encode (message : ServerPayload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end ServerPayload

/-- Server Message -/
structure ServerMessage where
  blockLength : BitVec 16
  schemaId : BitVec 16
  version : BitVec 16
  serverPayload : ServerPayload
  deriving DecidableEq, Repr

namespace ServerMessage

def encode (message : ServerMessage) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (ServerPayload.tag message.serverPayload)
    ++ (encodeUIntLE 2 message.schemaId
    ++ (encodeUIntLE 2 message.version
    ++ (ServerPayload.encode message.serverPayload))))

def decode (bytes : List UInt8) : Option (ServerMessage × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (templateId, bytes) ← decodeUIntLE 2 bytes
  let (schemaId, bytes) ← decodeUIntLE 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  let (serverPayload, bytes) ← ServerPayload.decode templateId bytes
  pure ({ blockLength, schemaId, version, serverPayload }, bytes)

theorem encode_length_pos (message : ServerMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ServerMessage) : (encode message).length ≤ 249 := by
  unfold encode
  cases message.serverPayload with
  | sequenceMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, SequenceMessage.encode_length]
    omega
  | retransmissionMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, RetransmissionMessage.encode_length]
    omega
  | terminateMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, TerminateMessage.encode_length]
    omega
  | sessionRejectMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, SessionRejectMessage.encode_length]
    omega
  | establishmentAckMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, EstablishmentAckMessage.encode_length]
    omega
  | establishmentRejectMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, EstablishmentRejectMessage.encode_length]
    omega
  | changePasswordAckMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, ChangePasswordAckMessage.encode_length]
    omega
  | changePasswordRejectMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, ChangePasswordRejectMessage.encode_length]
    omega
  | businessMessageRejectMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, BusinessMessageRejectMessage.encode_length]
    omega
  | executionReportMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, ExecutionReportMessage.encode_length]
    omega
  | orderMassCancelReportMessage inner =>
    simp only [ServerPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, OrderMassCancelReportMessage.encode_length]
    omega

@[simp] theorem decode_encode (message : ServerMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [ServerPayload.decode_encode, some_bind]
  rfl

end ServerMessage

/-- Server Packet -/
structure ServerPacket where
  serverMessage : List ServerMessage
  deriving DecidableEq, Repr

namespace ServerPacket

def encode (message : ServerPacket) : List UInt8 :=
  encodeMany ServerMessage.encode message.serverMessage

def decode (bytes : List UInt8) : Option ServerPacket := do
  let serverMessage ← decodeAll ServerMessage.decode bytes.length bytes
  pure { serverMessage }

theorem decode_encode (message : ServerPacket) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany ServerMessage.encode ServerMessage.decode ServerMessage.decode_encode ServerMessage.encode_length_pos message.serverMessage _ (encodeMany_length_ge ServerMessage.encode ServerMessage.encode_length_pos message.serverMessage), some_bind]
  rfl

end ServerPacket

end Omi.MoexAstsOrderentryTwimeV12Server
