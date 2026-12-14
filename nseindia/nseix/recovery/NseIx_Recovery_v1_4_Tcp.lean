import Wire

/-!
# National Stock Exchange of India Ltd Mtbt Tick Data Recovery v1.4

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

License: MIT No Attribution
-/

namespace Omi.NseindiaNseixRecoveryTbtV14Tcp

/-- Order Type: one byte code -/
def OrderType.codes : List UInt8 :=
  [0x42, 0x53]

inductive OrderType where
  | buyOrder -- Buy Order
  | sellOrder -- Sell Order
  | unlisted (byte : { byte : UInt8 // byte ∉ OrderType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace OrderType

def toByte : OrderType → UInt8
  | .buyOrder => 0x42
  | .sellOrder => 0x53
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : OrderType :=
  if byte = 0x42 then .buyOrder
  else .sellOrder

def ofByte (byte : UInt8) : OrderType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : OrderType) : ofByte value.toByte = value := by
  cases value with
  | buyOrder => decide
  | sellOrder => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : OrderType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (OrderType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : OrderType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : OrderType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : OrderType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end OrderType

/-- Identifier: one byte code -/
def Identifier.codes : List UInt8 :=
  [0x4F, 0x43]

inductive Identifier where
  | indicativeOpenPrice -- Indicative Open Price
  | indicativeClosePrice -- Indicative Close Price
  | unlisted (byte : { byte : UInt8 // byte ∉ Identifier.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Identifier

def toByte : Identifier → UInt8
  | .indicativeOpenPrice => 0x4F
  | .indicativeClosePrice => 0x43
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Identifier :=
  if byte = 0x4F then .indicativeOpenPrice
  else .indicativeClosePrice

def ofByte (byte : UInt8) : Identifier :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Identifier) : ofByte value.toByte = value := by
  cases value with
  | indicativeOpenPrice => decide
  | indicativeClosePrice => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Identifier) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Identifier × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Identifier) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Identifier) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Identifier) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Identifier

/-- Request Status: one byte code -/
def RequestStatus.codes : List UInt8 :=
  [0x53, 0x45]

inductive RequestStatus where
  | success -- Success
  | error -- Error
  | unlisted (byte : { byte : UInt8 // byte ∉ RequestStatus.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace RequestStatus

def toByte : RequestStatus → UInt8
  | .success => 0x53
  | .error => 0x45
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : RequestStatus :=
  if byte = 0x53 then .success
  else .error

def ofByte (byte : UInt8) : RequestStatus :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : RequestStatus) : ofByte value.toByte = value := by
  cases value with
  | success => decide
  | error => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : RequestStatus) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (RequestStatus × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : RequestStatus) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : RequestStatus) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : RequestStatus) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end RequestStatus

/-- New Order Message: 29 bytes -/
structure NewOrderMessage where
  timestamp : BitVec 64
  orderId : Alpha 8
  token : BitVec 32
  orderType : OrderType
  price : BitVec 32
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace NewOrderMessage

def encode (message : NewOrderMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.orderId
    ++ (encodeUIntLE 4 message.token
    ++ (OrderType.encode message.orderType
    ++ (encodeUIntLE 4 message.price
    ++ (encodeUIntLE 4 message.quantity)))))

def decode (bytes : List UInt8) : Option (NewOrderMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (orderType, bytes) ← OrderType.decode bytes
  let (price, bytes) ← decodeUIntLE 4 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, orderId, token, orderType, price, quantity }, bytes)

@[simp] theorem encode_length (message : NewOrderMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, OrderType.encode_length]

theorem encode_length_pos (message : NewOrderMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : NewOrderMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrderType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end NewOrderMessage

/-- Order Modification Message: 29 bytes -/
structure OrderModificationMessage where
  timestamp : BitVec 64
  orderId : Alpha 8
  token : BitVec 32
  orderType : OrderType
  price : BitVec 32
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace OrderModificationMessage

def encode (message : OrderModificationMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.orderId
    ++ (encodeUIntLE 4 message.token
    ++ (OrderType.encode message.orderType
    ++ (encodeUIntLE 4 message.price
    ++ (encodeUIntLE 4 message.quantity)))))

def decode (bytes : List UInt8) : Option (OrderModificationMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (orderType, bytes) ← OrderType.decode bytes
  let (price, bytes) ← decodeUIntLE 4 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, orderId, token, orderType, price, quantity }, bytes)

@[simp] theorem encode_length (message : OrderModificationMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, OrderType.encode_length]

theorem encode_length_pos (message : OrderModificationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderModificationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrderType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end OrderModificationMessage

/-- Order Cancellation Message: 29 bytes -/
structure OrderCancellationMessage where
  timestamp : BitVec 64
  orderId : Alpha 8
  token : BitVec 32
  orderType : OrderType
  price : BitVec 32
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace OrderCancellationMessage

def encode (message : OrderCancellationMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.orderId
    ++ (encodeUIntLE 4 message.token
    ++ (OrderType.encode message.orderType
    ++ (encodeUIntLE 4 message.price
    ++ (encodeUIntLE 4 message.quantity)))))

def decode (bytes : List UInt8) : Option (OrderCancellationMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (orderType, bytes) ← OrderType.decode bytes
  let (price, bytes) ← decodeUIntLE 4 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, orderId, token, orderType, price, quantity }, bytes)

@[simp] theorem encode_length (message : OrderCancellationMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, OrderType.encode_length]

theorem encode_length_pos (message : OrderCancellationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderCancellationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrderType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end OrderCancellationMessage

/-- Trade Message: 36 bytes -/
structure TradeMessage where
  timestamp : BitVec 64
  buyOrderId : Alpha 8
  sellOrderId : Alpha 8
  token : BitVec 32
  tradePrice : BitVec 32
  tradeQuantity : BitVec 32
  deriving DecidableEq, Repr

namespace TradeMessage

def encode (message : TradeMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.buyOrderId
    ++ (Alpha.encode message.sellOrderId
    ++ (encodeUIntLE 4 message.token
    ++ (encodeUIntLE 4 message.tradePrice
    ++ (encodeUIntLE 4 message.tradeQuantity)))))

def decode (bytes : List UInt8) : Option (TradeMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (buyOrderId, bytes) ← Alpha.decode 8 bytes
  let (sellOrderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (tradePrice, bytes) ← decodeUIntLE 4 bytes
  let (tradeQuantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, buyOrderId, sellOrderId, token, tradePrice, tradeQuantity }, bytes)

@[simp] theorem encode_length (message : TradeMessage) : (encode message).length = 36 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : TradeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TradeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end TradeMessage

/-- New Spread Order Message: 29 bytes -/
structure NewSpreadOrderMessage where
  timestamp : BitVec 64
  orderId : Alpha 8
  token : BitVec 32
  orderType : OrderType
  price : BitVec 32
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace NewSpreadOrderMessage

def encode (message : NewSpreadOrderMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.orderId
    ++ (encodeUIntLE 4 message.token
    ++ (OrderType.encode message.orderType
    ++ (encodeUIntLE 4 message.price
    ++ (encodeUIntLE 4 message.quantity)))))

def decode (bytes : List UInt8) : Option (NewSpreadOrderMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (orderType, bytes) ← OrderType.decode bytes
  let (price, bytes) ← decodeUIntLE 4 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, orderId, token, orderType, price, quantity }, bytes)

@[simp] theorem encode_length (message : NewSpreadOrderMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, OrderType.encode_length]

theorem encode_length_pos (message : NewSpreadOrderMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : NewSpreadOrderMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrderType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end NewSpreadOrderMessage

/-- Spread Order Modification Message: 29 bytes -/
structure SpreadOrderModificationMessage where
  timestamp : BitVec 64
  orderId : Alpha 8
  token : BitVec 32
  orderType : OrderType
  price : BitVec 32
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace SpreadOrderModificationMessage

def encode (message : SpreadOrderModificationMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.orderId
    ++ (encodeUIntLE 4 message.token
    ++ (OrderType.encode message.orderType
    ++ (encodeUIntLE 4 message.price
    ++ (encodeUIntLE 4 message.quantity)))))

def decode (bytes : List UInt8) : Option (SpreadOrderModificationMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (orderType, bytes) ← OrderType.decode bytes
  let (price, bytes) ← decodeUIntLE 4 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, orderId, token, orderType, price, quantity }, bytes)

@[simp] theorem encode_length (message : SpreadOrderModificationMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, OrderType.encode_length]

theorem encode_length_pos (message : SpreadOrderModificationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpreadOrderModificationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrderType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end SpreadOrderModificationMessage

/-- Spread Order Cancellation Message: 29 bytes -/
structure SpreadOrderCancellationMessage where
  timestamp : BitVec 64
  orderId : Alpha 8
  token : BitVec 32
  orderType : OrderType
  price : BitVec 32
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace SpreadOrderCancellationMessage

def encode (message : SpreadOrderCancellationMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.orderId
    ++ (encodeUIntLE 4 message.token
    ++ (OrderType.encode message.orderType
    ++ (encodeUIntLE 4 message.price
    ++ (encodeUIntLE 4 message.quantity)))))

def decode (bytes : List UInt8) : Option (SpreadOrderCancellationMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (orderType, bytes) ← OrderType.decode bytes
  let (price, bytes) ← decodeUIntLE 4 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, orderId, token, orderType, price, quantity }, bytes)

@[simp] theorem encode_length (message : SpreadOrderCancellationMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, OrderType.encode_length]

theorem encode_length_pos (message : SpreadOrderCancellationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpreadOrderCancellationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrderType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end SpreadOrderCancellationMessage

/-- Spread Trade Message: 36 bytes -/
structure SpreadTradeMessage where
  timestamp : BitVec 64
  buyOrderId : Alpha 8
  sellOrderId : Alpha 8
  token : BitVec 32
  tradePrice : BitVec 32
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace SpreadTradeMessage

def encode (message : SpreadTradeMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.buyOrderId
    ++ (Alpha.encode message.sellOrderId
    ++ (encodeUIntLE 4 message.token
    ++ (encodeUIntLE 4 message.tradePrice
    ++ (encodeUIntLE 4 message.quantity)))))

def decode (bytes : List UInt8) : Option (SpreadTradeMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (buyOrderId, bytes) ← Alpha.decode 8 bytes
  let (sellOrderId, bytes) ← Alpha.decode 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (tradePrice, bytes) ← decodeUIntLE 4 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, buyOrderId, sellOrderId, token, tradePrice, quantity }, bytes)

@[simp] theorem encode_length (message : SpreadTradeMessage) : (encode message).length = 36 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : SpreadTradeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpreadTradeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end SpreadTradeMessage

/-- Market Status Message: 18 bytes -/
structure MarketStatusMessage where
  timestamp : BitVec 64
  instrument : Alpha 6
  status : BitVec 16
  sessionIndc : BitVec 16
  deriving DecidableEq, Repr

namespace MarketStatusMessage

def encode (message : MarketStatusMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (Alpha.encode message.instrument
    ++ (encodeUIntLE 2 message.status
    ++ (encodeUIntLE 2 message.sessionIndc)))

def decode (bytes : List UInt8) : Option (MarketStatusMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (instrument, bytes) ← Alpha.decode 6 bytes
  let (status, bytes) ← decodeUIntLE 2 bytes
  let (sessionIndc, bytes) ← decodeUIntLE 2 bytes
  pure ({ timestamp, instrument, status, sessionIndc }, bytes)

@[simp] theorem encode_length (message : MarketStatusMessage) : (encode message).length = 18 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : MarketStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketStatusMessage

/-- Indicative Price And Quantity Message: 21 bytes -/
structure IndicativePriceAndQuantityMessage where
  timestamp : BitVec 64
  token : BitVec 32
  identifier : Identifier
  indicativePrice : BitVec 32
  indicativeQuantity : BitVec 32
  deriving DecidableEq, Repr

namespace IndicativePriceAndQuantityMessage

def encode (message : IndicativePriceAndQuantityMessage) : List UInt8 :=
  encodeUIntLE 8 message.timestamp
    ++ (encodeUIntLE 4 message.token
    ++ (Identifier.encode message.identifier
    ++ (encodeUIntLE 4 message.indicativePrice
    ++ (encodeUIntLE 4 message.indicativeQuantity))))

def decode (bytes : List UInt8) : Option (IndicativePriceAndQuantityMessage × List UInt8) := do
  let (timestamp, bytes) ← decodeUIntLE 8 bytes
  let (token, bytes) ← decodeUIntLE 4 bytes
  let (identifier, bytes) ← Identifier.decode bytes
  let (indicativePrice, bytes) ← decodeUIntLE 4 bytes
  let (indicativeQuantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ timestamp, token, identifier, indicativePrice, indicativeQuantity }, bytes)

@[simp] theorem encode_length (message : IndicativePriceAndQuantityMessage) : (encode message).length = 21 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Identifier.encode_length]

theorem encode_length_pos (message : IndicativePriceAndQuantityMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : IndicativePriceAndQuantityMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Identifier.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end IndicativePriceAndQuantityMessage

/-- Heartbeat Message: 4 bytes -/
structure HeartbeatMessage where
  lastSequenceNo : BitVec 32
  deriving DecidableEq, Repr

namespace HeartbeatMessage

def encode (message : HeartbeatMessage) : List UInt8 :=
  encodeUIntLE 4 message.lastSequenceNo

def decode (bytes : List UInt8) : Option (HeartbeatMessage × List UInt8) := do
  let (lastSequenceNo, bytes) ← decodeUIntLE 4 bytes
  pure ({ lastSequenceNo }, bytes)

@[simp] theorem encode_length (message : HeartbeatMessage) : (encode message).length = 4 := by
  unfold encode
  simp only [encodeUIntLE_length]

theorem encode_length_pos (message : HeartbeatMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : HeartbeatMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end HeartbeatMessage

/-- Tick Data Recovery Response Message: 1 bytes -/
structure TickDataRecoveryResponseMessage where
  requestStatus : RequestStatus
  deriving DecidableEq, Repr

namespace TickDataRecoveryResponseMessage

def encode (message : TickDataRecoveryResponseMessage) : List UInt8 :=
  RequestStatus.encode message.requestStatus

def decode (bytes : List UInt8) : Option (TickDataRecoveryResponseMessage × List UInt8) := do
  let (requestStatus, bytes) ← RequestStatus.decode bytes
  pure ({ requestStatus }, bytes)

@[simp] theorem encode_length (message : TickDataRecoveryResponseMessage) : (encode message).length = 1 := by
  unfold encode
  simp only [RequestStatus.encode_length]

theorem encode_length_pos (message : TickDataRecoveryResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TickDataRecoveryResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [RequestStatus.decode_encode, some_bind]
  rfl

end TickDataRecoveryResponseMessage

/-- Any Payload, selected by Message Type -/
inductive Payload where
  | newOrderMessage (message : NewOrderMessage) -- "N" 0x4E
  | orderModificationMessage (message : OrderModificationMessage) -- "M" 0x4D
  | orderCancellationMessage (message : OrderCancellationMessage) -- "X" 0x58
  | tradeMessage (message : TradeMessage) -- "T" 0x54
  | newSpreadOrderMessage (message : NewSpreadOrderMessage) -- "G" 0x47
  | spreadOrderModificationMessage (message : SpreadOrderModificationMessage) -- "H" 0x48
  | spreadOrderCancellationMessage (message : SpreadOrderCancellationMessage) -- "J" 0x4A
  | spreadTradeMessage (message : SpreadTradeMessage) -- "K" 0x4B
  | marketStatusMessage (message : MarketStatusMessage) -- "S" 0x53
  | indicativePriceAndQuantityMessage (message : IndicativePriceAndQuantityMessage) -- "P" 0x50
  | heartbeatMessage (message : HeartbeatMessage) -- "Z" 0x5A
  | tickDataRecoveryResponseMessage (message : TickDataRecoveryResponseMessage) -- "Y" 0x59
  deriving DecidableEq, Repr

namespace Payload

/-- The Message Type each message is sent under -/
def tag : Payload → BitVec 8
  | .newOrderMessage _ => 78
  | .orderModificationMessage _ => 77
  | .orderCancellationMessage _ => 88
  | .tradeMessage _ => 84
  | .newSpreadOrderMessage _ => 71
  | .spreadOrderModificationMessage _ => 72
  | .spreadOrderCancellationMessage _ => 74
  | .spreadTradeMessage _ => 75
  | .marketStatusMessage _ => 83
  | .indicativePriceAndQuantityMessage _ => 80
  | .heartbeatMessage _ => 90
  | .tickDataRecoveryResponseMessage _ => 89

def encode : Payload → List UInt8
  | .newOrderMessage message => NewOrderMessage.encode message
  | .orderModificationMessage message => OrderModificationMessage.encode message
  | .orderCancellationMessage message => OrderCancellationMessage.encode message
  | .tradeMessage message => TradeMessage.encode message
  | .newSpreadOrderMessage message => NewSpreadOrderMessage.encode message
  | .spreadOrderModificationMessage message => SpreadOrderModificationMessage.encode message
  | .spreadOrderCancellationMessage message => SpreadOrderCancellationMessage.encode message
  | .spreadTradeMessage message => SpreadTradeMessage.encode message
  | .marketStatusMessage message => MarketStatusMessage.encode message
  | .indicativePriceAndQuantityMessage message => IndicativePriceAndQuantityMessage.encode message
  | .heartbeatMessage message => HeartbeatMessage.encode message
  | .tickDataRecoveryResponseMessage message => TickDataRecoveryResponseMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 36 := by
  cases message with
  | newOrderMessage inner =>
    simp only [encode, NewOrderMessage.encode_length]
    omega
  | orderModificationMessage inner =>
    simp only [encode, OrderModificationMessage.encode_length]
    omega
  | orderCancellationMessage inner =>
    simp only [encode, OrderCancellationMessage.encode_length]
    omega
  | tradeMessage inner =>
    simp only [encode, TradeMessage.encode_length]
    omega
  | newSpreadOrderMessage inner =>
    simp only [encode, NewSpreadOrderMessage.encode_length]
    omega
  | spreadOrderModificationMessage inner =>
    simp only [encode, SpreadOrderModificationMessage.encode_length]
    omega
  | spreadOrderCancellationMessage inner =>
    simp only [encode, SpreadOrderCancellationMessage.encode_length]
    omega
  | spreadTradeMessage inner =>
    simp only [encode, SpreadTradeMessage.encode_length]
    omega
  | marketStatusMessage inner =>
    simp only [encode, MarketStatusMessage.encode_length]
    omega
  | indicativePriceAndQuantityMessage inner =>
    simp only [encode, IndicativePriceAndQuantityMessage.encode_length]
    omega
  | heartbeatMessage inner =>
    simp only [encode, HeartbeatMessage.encode_length]
    omega
  | tickDataRecoveryResponseMessage inner =>
    simp only [encode, TickDataRecoveryResponseMessage.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 78 then (NewOrderMessage.decode bytes).map fun (message, rest) => (.newOrderMessage message, rest)
  else if tag = 77 then (OrderModificationMessage.decode bytes).map fun (message, rest) => (.orderModificationMessage message, rest)
  else if tag = 88 then (OrderCancellationMessage.decode bytes).map fun (message, rest) => (.orderCancellationMessage message, rest)
  else if tag = 84 then (TradeMessage.decode bytes).map fun (message, rest) => (.tradeMessage message, rest)
  else if tag = 71 then (NewSpreadOrderMessage.decode bytes).map fun (message, rest) => (.newSpreadOrderMessage message, rest)
  else if tag = 72 then (SpreadOrderModificationMessage.decode bytes).map fun (message, rest) => (.spreadOrderModificationMessage message, rest)
  else if tag = 74 then (SpreadOrderCancellationMessage.decode bytes).map fun (message, rest) => (.spreadOrderCancellationMessage message, rest)
  else if tag = 75 then (SpreadTradeMessage.decode bytes).map fun (message, rest) => (.spreadTradeMessage message, rest)
  else if tag = 83 then (MarketStatusMessage.decode bytes).map fun (message, rest) => (.marketStatusMessage message, rest)
  else if tag = 80 then (IndicativePriceAndQuantityMessage.decode bytes).map fun (message, rest) => (.indicativePriceAndQuantityMessage message, rest)
  else if tag = 90 then (HeartbeatMessage.decode bytes).map fun (message, rest) => (.heartbeatMessage message, rest)
  else if tag = 89 then (TickDataRecoveryResponseMessage.decode bytes).map fun (message, rest) => (.tickDataRecoveryResponseMessage message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Stream Packet -/
structure StreamPacket where
  streamId : BitVec 16
  sequenceNumber : BitVec 32
  payload : Payload
  deriving DecidableEq, Repr

namespace StreamPacket

def encodeBody (message : StreamPacket) : List UInt8 :=
  encodeUIntLE 2 message.streamId
    ++ (encodeUIntLE 4 message.sequenceNumber
    ++ (encodeUInt 1 (Payload.tag message.payload)
    ++ (Payload.encode message.payload)))

def decodeBody (bytes : List UInt8) : Option (StreamPacket × List UInt8) := do
  let (streamId, bytes) ← decodeUIntLE 2 bytes
  let (sequenceNumber, bytes) ← decodeUIntLE 4 bytes
  let (messageType, bytes) ← decodeUInt 1 bytes
  let (payload, bytes) ← Payload.decode messageType bytes
  pure ({ streamId, sequenceNumber, payload }, bytes)

theorem decodeBody_encodeBody (message : StreamPacket) (rest : List UInt8) :
    decodeBody (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Payload.decode_encode, some_bind]
  rfl

/-- Every body fits the length prefix -/
theorem encodeBody_length_lt (message : StreamPacket) : (encodeBody message).length + 2 < 256 ^ 2 := by
  unfold encodeBody
  cases message.payload with
  | newOrderMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, NewOrderMessage.encode_length]
    omega
  | orderModificationMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, OrderModificationMessage.encode_length]
    omega
  | orderCancellationMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, OrderCancellationMessage.encode_length]
    omega
  | tradeMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, TradeMessage.encode_length]
    omega
  | newSpreadOrderMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, NewSpreadOrderMessage.encode_length]
    omega
  | spreadOrderModificationMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, SpreadOrderModificationMessage.encode_length]
    omega
  | spreadOrderCancellationMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, SpreadOrderCancellationMessage.encode_length]
    omega
  | spreadTradeMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, SpreadTradeMessage.encode_length]
    omega
  | marketStatusMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, MarketStatusMessage.encode_length]
    omega
  | indicativePriceAndQuantityMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, IndicativePriceAndQuantityMessage.encode_length]
    omega
  | heartbeatMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, HeartbeatMessage.encode_length]
    omega
  | tickDataRecoveryResponseMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, TickDataRecoveryResponseMessage.encode_length]
    omega

/-- Size rule: Message Length counts the bytes after it plus 2, so it is written from the body and checked on decode -/
def encode : StreamPacket → List UInt8 :=
  encodeFramedLE 2 2 encodeBody

def decode : List UInt8 → Option (StreamPacket × List UInt8) :=
  decodeFramedLE 2 2 decodeBody

@[simp] theorem decode_encode (message : StreamPacket) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) :=
  decodeFramedLE_encodeFramedLE 2 2 encodeBody decodeBody message (decodeBody_encodeBody message) (encodeBody_length_lt message) rest

theorem encode_length_pos (message : StreamPacket) : (encode message).length > 0 := by
  unfold encode
  rw [encodeFramedLE_length]
  omega

end StreamPacket

/-- Packet -/
structure Packet where
  streamPacket : List StreamPacket
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  encodeMany StreamPacket.encode message.streamPacket

def decode (bytes : List UInt8) : Option Packet := do
  let streamPacket ← decodeAll StreamPacket.decode bytes.length bytes
  pure { streamPacket }

theorem decode_encode (message : Packet) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany StreamPacket.encode StreamPacket.decode StreamPacket.decode_encode StreamPacket.encode_length_pos message.streamPacket _ (encodeMany_length_ge StreamPacket.encode StreamPacket.encode_length_pos message.streamPacket), some_bind]
  rfl

end Packet

end Omi.NseindiaNseixRecoveryTbtV14Tcp
