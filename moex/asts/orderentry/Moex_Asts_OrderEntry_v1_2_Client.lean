import Wire

/-!
# Moscow Exchange ASTS Order Entry v1.2

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Client Message is not framed: its size rule is not the length plus a constant the frame proof
covers

License: MIT No Attribution
-/

namespace Omi.MoexAstsOrderentryTwimeV12Client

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

/-- Retransmit Request Message: 20 bytes -/
structure RetransmitRequestMessage where
  sendingTime : BitVec 64
  beginSeqNo : BitVec 64
  count : BitVec 32
  deriving DecidableEq, Repr

namespace RetransmitRequestMessage

def encode (message : RetransmitRequestMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.beginSeqNo
    ++ (encodeUIntLE 4 message.count))

def decode (bytes : List UInt8) : Option (RetransmitRequestMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (beginSeqNo, bytes) ← decodeUIntLE 8 bytes
  let (count, bytes) ← decodeUIntLE 4 bytes
  pure ({ sendingTime, beginSeqNo, count }, bytes)

@[simp] theorem encode_length (message : RetransmitRequestMessage) : (encode message).length = 20 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : RetransmitRequestMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : RetransmitRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end RetransmitRequestMessage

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

/-- Establish Message: 30 bytes -/
structure EstablishMessage where
  sendingTime : BitVec 64
  keepAliveInterval : BitVec 16
  username : Alpha 12
  password : Alpha 8
  deriving DecidableEq, Repr

namespace EstablishMessage

def encode (message : EstablishMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 2 message.keepAliveInterval
    ++ (Alpha.encode message.username
    ++ (Alpha.encode message.password)))

def decode (bytes : List UInt8) : Option (EstablishMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (keepAliveInterval, bytes) ← decodeUIntLE 2 bytes
  let (username, bytes) ← Alpha.decode 12 bytes
  let (password, bytes) ← Alpha.decode 8 bytes
  pure ({ sendingTime, keepAliveInterval, username, password }, bytes)

@[simp] theorem encode_length (message : EstablishMessage) : (encode message).length = 30 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : EstablishMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EstablishMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end EstablishMessage

/-- Change Password Message: 24 bytes -/
structure ChangePasswordMessage where
  sendingTime : BitVec 64
  password : Alpha 8
  newPassword : Alpha 8
  deriving DecidableEq, Repr

namespace ChangePasswordMessage

def encode (message : ChangePasswordMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (Alpha.encode message.password
    ++ (Alpha.encode message.newPassword))

def decode (bytes : List UInt8) : Option (ChangePasswordMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (password, bytes) ← Alpha.decode 8 bytes
  let (newPassword, bytes) ← Alpha.decode 8 bytes
  pure ({ sendingTime, password, newPassword }, bytes)

@[simp] theorem encode_length (message : ChangePasswordMessage) : (encode message).length = 24 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : ChangePasswordMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ChangePasswordMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ChangePasswordMessage

/-- New Order Single Message: 136 bytes -/
structure NewOrderSingleMessage where
  sendingTime : BitVec 64
  clOrdId : BitVec 64
  effectiveTime : BitVec 64
  price : BitVec 64
  orderQty : BitVec 64
  maxFloor : BitVec 64
  cashOrderQty : BitVec 64
  side : BitVec 8
  ordType : OrdType
  maxPriceLevels : BitVec 8
  timeInForceOptional : BitVec 8
  orderRestrictionOptional : BitVec 8
  tradeThruTime : TradeThruTime
  liquidityType : LiquidityType
  account : Alpha 12
  secondaryClOrdId : Alpha 12
  clientCode : Alpha 12
  board : Alpha 4
  symbol : Alpha 12
  brokerRef : Alpha 20
  complianceId : ComplianceId
  deriving DecidableEq, Repr

namespace NewOrderSingleMessage

def encode (message : NewOrderSingleMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUIntLE 8 message.effectiveTime
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 8 message.orderQty
    ++ (encodeUIntLE 8 message.maxFloor
    ++ (encodeUIntLE 8 message.cashOrderQty
    ++ (encodeUInt 1 message.side
    ++ (OrdType.encode message.ordType
    ++ (encodeUInt 1 message.maxPriceLevels
    ++ (encodeUInt 1 message.timeInForceOptional
    ++ (encodeUInt 1 message.orderRestrictionOptional
    ++ (TradeThruTime.encode message.tradeThruTime
    ++ (LiquidityType.encode message.liquidityType
    ++ (Alpha.encode message.account
    ++ (Alpha.encode message.secondaryClOrdId
    ++ (Alpha.encode message.clientCode
    ++ (Alpha.encode message.board
    ++ (Alpha.encode message.symbol
    ++ (Alpha.encode message.brokerRef
    ++ (ComplianceId.encode message.complianceId))))))))))))))))))))

def decode (bytes : List UInt8) : Option (NewOrderSingleMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (effectiveTime, bytes) ← decodeUIntLE 8 bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (orderQty, bytes) ← decodeUIntLE 8 bytes
  let (maxFloor, bytes) ← decodeUIntLE 8 bytes
  let (cashOrderQty, bytes) ← decodeUIntLE 8 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (ordType, bytes) ← OrdType.decode bytes
  let (maxPriceLevels, bytes) ← decodeUInt 1 bytes
  let (timeInForceOptional, bytes) ← decodeUInt 1 bytes
  let (orderRestrictionOptional, bytes) ← decodeUInt 1 bytes
  let (tradeThruTime, bytes) ← TradeThruTime.decode bytes
  let (liquidityType, bytes) ← LiquidityType.decode bytes
  let (account, bytes) ← Alpha.decode 12 bytes
  let (secondaryClOrdId, bytes) ← Alpha.decode 12 bytes
  let (clientCode, bytes) ← Alpha.decode 12 bytes
  let (board, bytes) ← Alpha.decode 4 bytes
  let (symbol, bytes) ← Alpha.decode 12 bytes
  let (brokerRef, bytes) ← Alpha.decode 20 bytes
  let (complianceId, bytes) ← ComplianceId.decode bytes
  pure ({ sendingTime, clOrdId, effectiveTime, price, orderQty, maxFloor, cashOrderQty, side, ordType, maxPriceLevels, timeInForceOptional, orderRestrictionOptional, tradeThruTime, liquidityType, account, secondaryClOrdId, clientCode, board, symbol, brokerRef, complianceId }, bytes)

@[simp] theorem encode_length (message : NewOrderSingleMessage) : (encode message).length = 136 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, OrdType.encode_length, TradeThruTime.encode_length, LiquidityType.encode_length, Alpha.encode_length, ComplianceId.encode_length]

theorem encode_length_pos (message : NewOrderSingleMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : NewOrderSingleMessage) (rest : List UInt8) :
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

end NewOrderSingleMessage

/-- Order Cancel Request Message: 32 bytes -/
structure OrderCancelRequestMessage where
  sendingTime : BitVec 64
  clOrdId : BitVec 64
  origClOrdId : BitVec 64
  orderId : BitVec 64
  deriving DecidableEq, Repr

namespace OrderCancelRequestMessage

def encode (message : OrderCancelRequestMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUIntLE 8 message.origClOrdId
    ++ (encodeUIntLE 8 message.orderId)))

def decode (bytes : List UInt8) : Option (OrderCancelRequestMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (origClOrdId, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  pure ({ sendingTime, clOrdId, origClOrdId, orderId }, bytes)

@[simp] theorem encode_length (message : OrderCancelRequestMessage) : (encode message).length = 32 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : OrderCancelRequestMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderCancelRequestMessage) (rest : List UInt8) :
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

end OrderCancelRequestMessage

/-- Order Mass Cancel Request Message: 69 bytes -/
structure OrderMassCancelRequestMessage where
  sendingTime : BitVec 64
  clOrdId : BitVec 64
  sideOptional : BitVec 8
  account : Alpha 12
  secondaryClOrdId : Alpha 12
  clientCode : Alpha 12
  board : Alpha 4
  symbol : Alpha 12
  deriving DecidableEq, Repr

namespace OrderMassCancelRequestMessage

def encode (message : OrderMassCancelRequestMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUInt 1 message.sideOptional
    ++ (Alpha.encode message.account
    ++ (Alpha.encode message.secondaryClOrdId
    ++ (Alpha.encode message.clientCode
    ++ (Alpha.encode message.board
    ++ (Alpha.encode message.symbol)))))))

def decode (bytes : List UInt8) : Option (OrderMassCancelRequestMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (sideOptional, bytes) ← decodeUInt 1 bytes
  let (account, bytes) ← Alpha.decode 12 bytes
  let (secondaryClOrdId, bytes) ← Alpha.decode 12 bytes
  let (clientCode, bytes) ← Alpha.decode 12 bytes
  let (board, bytes) ← Alpha.decode 4 bytes
  let (symbol, bytes) ← Alpha.decode 12 bytes
  pure ({ sendingTime, clOrdId, sideOptional, account, secondaryClOrdId, clientCode, board, symbol }, bytes)

@[simp] theorem encode_length (message : OrderMassCancelRequestMessage) : (encode message).length = 69 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : OrderMassCancelRequestMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderMassCancelRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [Alpha.decode_encode, some_bind]
  rfl

end OrderMassCancelRequestMessage

/-- Order Replace Request Message: 122 bytes -/
structure OrderReplaceRequestMessage where
  sendingTime : BitVec 64
  clOrdId : BitVec 64
  orderId : BitVec 64
  origClOrdId : BitVec 64
  price : BitVec 64
  orderQty : BitVec 64
  side : BitVec 8
  account : Alpha 12
  secondaryClOrdId : Alpha 12
  clientCode : Alpha 12
  board : Alpha 4
  symbol : Alpha 12
  brokerRef : Alpha 20
  complianceId : ComplianceId
  deriving DecidableEq, Repr

namespace OrderReplaceRequestMessage

def encode (message : OrderReplaceRequestMessage) : List UInt8 :=
  encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 8 message.clOrdId
    ++ (encodeUIntLE 8 message.orderId
    ++ (encodeUIntLE 8 message.origClOrdId
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 8 message.orderQty
    ++ (encodeUInt 1 message.side
    ++ (Alpha.encode message.account
    ++ (Alpha.encode message.secondaryClOrdId
    ++ (Alpha.encode message.clientCode
    ++ (Alpha.encode message.board
    ++ (Alpha.encode message.symbol
    ++ (Alpha.encode message.brokerRef
    ++ (ComplianceId.encode message.complianceId)))))))))))))

def decode (bytes : List UInt8) : Option (OrderReplaceRequestMessage × List UInt8) := do
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (origClOrdId, bytes) ← decodeUIntLE 8 bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (orderQty, bytes) ← decodeUIntLE 8 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (account, bytes) ← Alpha.decode 12 bytes
  let (secondaryClOrdId, bytes) ← Alpha.decode 12 bytes
  let (clientCode, bytes) ← Alpha.decode 12 bytes
  let (board, bytes) ← Alpha.decode 4 bytes
  let (symbol, bytes) ← Alpha.decode 12 bytes
  let (brokerRef, bytes) ← Alpha.decode 20 bytes
  let (complianceId, bytes) ← ComplianceId.decode bytes
  pure ({ sendingTime, clOrdId, orderId, origClOrdId, price, orderQty, side, account, secondaryClOrdId, clientCode, board, symbol, brokerRef, complianceId }, bytes)

@[simp] theorem encode_length (message : OrderReplaceRequestMessage) : (encode message).length = 122 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, ComplianceId.encode_length]

theorem encode_length_pos (message : OrderReplaceRequestMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderReplaceRequestMessage) (rest : List UInt8) :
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

end OrderReplaceRequestMessage

/-- Any Client Payload, selected by Template Id -/
inductive ClientPayload where
  | sequenceMessage (message : SequenceMessage) -- 1
  | retransmitRequestMessage (message : RetransmitRequestMessage) -- 2
  | terminateMessage (message : TerminateMessage) -- 4
  | establishMessage (message : EstablishMessage) -- 6
  | changePasswordMessage (message : ChangePasswordMessage) -- 9
  | newOrderSingleMessage (message : NewOrderSingleMessage) -- 13
  | orderCancelRequestMessage (message : OrderCancelRequestMessage) -- 14
  | orderMassCancelRequestMessage (message : OrderMassCancelRequestMessage) -- 15
  | orderReplaceRequestMessage (message : OrderReplaceRequestMessage) -- 16
  deriving DecidableEq, Repr

namespace ClientPayload

/-- The Template Id each message is sent under -/
def tag : ClientPayload → BitVec 16
  | .sequenceMessage _ => 1
  | .retransmitRequestMessage _ => 2
  | .terminateMessage _ => 4
  | .establishMessage _ => 6
  | .changePasswordMessage _ => 9
  | .newOrderSingleMessage _ => 13
  | .orderCancelRequestMessage _ => 14
  | .orderMassCancelRequestMessage _ => 15
  | .orderReplaceRequestMessage _ => 16

def encode : ClientPayload → List UInt8
  | .sequenceMessage message => SequenceMessage.encode message
  | .retransmitRequestMessage message => RetransmitRequestMessage.encode message
  | .terminateMessage message => TerminateMessage.encode message
  | .establishMessage message => EstablishMessage.encode message
  | .changePasswordMessage message => ChangePasswordMessage.encode message
  | .newOrderSingleMessage message => NewOrderSingleMessage.encode message
  | .orderCancelRequestMessage message => OrderCancelRequestMessage.encode message
  | .orderMassCancelRequestMessage message => OrderMassCancelRequestMessage.encode message
  | .orderReplaceRequestMessage message => OrderReplaceRequestMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : ClientPayload) : (encode message).length ≤ 136 := by
  cases message with
  | sequenceMessage inner =>
    simp only [encode, SequenceMessage.encode_length]
    omega
  | retransmitRequestMessage inner =>
    simp only [encode, RetransmitRequestMessage.encode_length]
    omega
  | terminateMessage inner =>
    simp only [encode, TerminateMessage.encode_length]
    omega
  | establishMessage inner =>
    simp only [encode, EstablishMessage.encode_length]
    omega
  | changePasswordMessage inner =>
    simp only [encode, ChangePasswordMessage.encode_length]
    omega
  | newOrderSingleMessage inner =>
    simp only [encode, NewOrderSingleMessage.encode_length]
    omega
  | orderCancelRequestMessage inner =>
    simp only [encode, OrderCancelRequestMessage.encode_length]
    omega
  | orderMassCancelRequestMessage inner =>
    simp only [encode, OrderMassCancelRequestMessage.encode_length]
    omega
  | orderReplaceRequestMessage inner =>
    simp only [encode, OrderReplaceRequestMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (ClientPayload × List UInt8) :=
  if tag = 1 then (SequenceMessage.decode bytes).map fun (message, rest) => (.sequenceMessage message, rest)
  else if tag = 2 then (RetransmitRequestMessage.decode bytes).map fun (message, rest) => (.retransmitRequestMessage message, rest)
  else if tag = 4 then (TerminateMessage.decode bytes).map fun (message, rest) => (.terminateMessage message, rest)
  else if tag = 6 then (EstablishMessage.decode bytes).map fun (message, rest) => (.establishMessage message, rest)
  else if tag = 9 then (ChangePasswordMessage.decode bytes).map fun (message, rest) => (.changePasswordMessage message, rest)
  else if tag = 13 then (NewOrderSingleMessage.decode bytes).map fun (message, rest) => (.newOrderSingleMessage message, rest)
  else if tag = 14 then (OrderCancelRequestMessage.decode bytes).map fun (message, rest) => (.orderCancelRequestMessage message, rest)
  else if tag = 15 then (OrderMassCancelRequestMessage.decode bytes).map fun (message, rest) => (.orderMassCancelRequestMessage message, rest)
  else if tag = 16 then (OrderReplaceRequestMessage.decode bytes).map fun (message, rest) => (.orderReplaceRequestMessage message, rest)
  else none

@[simp] theorem decode_encode (message : ClientPayload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end ClientPayload

/-- Client Message -/
structure ClientMessage where
  blockLength : BitVec 16
  schemaId : BitVec 16
  version : BitVec 16
  clientPayload : ClientPayload
  deriving DecidableEq, Repr

namespace ClientMessage

def encode (message : ClientMessage) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (ClientPayload.tag message.clientPayload)
    ++ (encodeUIntLE 2 message.schemaId
    ++ (encodeUIntLE 2 message.version
    ++ (ClientPayload.encode message.clientPayload))))

def decode (bytes : List UInt8) : Option (ClientMessage × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (templateId, bytes) ← decodeUIntLE 2 bytes
  let (schemaId, bytes) ← decodeUIntLE 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  let (clientPayload, bytes) ← ClientPayload.decode templateId bytes
  pure ({ blockLength, schemaId, version, clientPayload }, bytes)

theorem encode_length_pos (message : ClientMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ClientMessage) : (encode message).length ≤ 144 := by
  unfold encode
  cases message.clientPayload with
  | sequenceMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, SequenceMessage.encode_length]
    omega
  | retransmitRequestMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, RetransmitRequestMessage.encode_length]
    omega
  | terminateMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, TerminateMessage.encode_length]
    omega
  | establishMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, EstablishMessage.encode_length]
    omega
  | changePasswordMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, ChangePasswordMessage.encode_length]
    omega
  | newOrderSingleMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, NewOrderSingleMessage.encode_length]
    omega
  | orderCancelRequestMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, OrderCancelRequestMessage.encode_length]
    omega
  | orderMassCancelRequestMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, OrderMassCancelRequestMessage.encode_length]
    omega
  | orderReplaceRequestMessage inner =>
    simp only [ClientPayload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, OrderReplaceRequestMessage.encode_length]
    omega

@[simp] theorem decode_encode (message : ClientMessage) (rest : List UInt8) :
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
  rw [ClientPayload.decode_encode, some_bind]
  rfl

end ClientMessage

/-- Client Packet -/
structure ClientPacket where
  clientMessage : List ClientMessage
  deriving DecidableEq, Repr

namespace ClientPacket

def encode (message : ClientPacket) : List UInt8 :=
  encodeMany ClientMessage.encode message.clientMessage

def decode (bytes : List UInt8) : Option ClientPacket := do
  let clientMessage ← decodeAll ClientMessage.decode bytes.length bytes
  pure { clientMessage }

theorem decode_encode (message : ClientPacket) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany ClientMessage.encode ClientMessage.decode ClientMessage.decode_encode ClientMessage.encode_length_pos message.clientMessage _ (encodeMany_length_ge ClientMessage.encode ClientMessage.encode_length_pos message.clientMessage), some_bind]
  rfl

end ClientPacket

end Omi.MoexAstsOrderentryTwimeV12Client
