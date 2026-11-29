import Wire

/-!
# Moscow Exchange SIMBA ASTS Instrument Definitions v1.13

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Msg Flags is a bit field set, proven as its 2 byte integer rather than bit by bit

License: MIT No Attribution
-/

namespace Omi.MoexAstsInstrumentdefinitionsSimbaV113

/-- Trading Session Id: one byte code -/
def TradingSessionId.codes : List UInt8 :=
  [0x4E, 0x4F, 0x43, 0x46, 0x42, 0x54, 0x53, 0x4C, 0x44, 0x49, 0x45, 0x41, 0x61, 0x62, 0x70]

inductive TradingSessionId where
  | unavailable -- Unavailable
  | opening -- Opening
  | closed -- Closed
  | closing -- Closing
  | break_ -- Break
  | trading -- Trading
  | aOpening -- A Opening
  | aClosing -- A Closing
  | aLargePackages -- A Large Packages
  | aDiscrete -- A Discrete
  | aClosingPrice -- A Closing Price
  | aBidCollection -- A Bid Collection
  | aTrades -- A Trades
  | aBidsBlocked -- A Bids Blocked
  | aBidsExcecute -- A Bids Excecute
  | unlisted (byte : { byte : UInt8 // byte ∉ TradingSessionId.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TradingSessionId

def toByte : TradingSessionId → UInt8
  | .unavailable => 0x4E
  | .opening => 0x4F
  | .closed => 0x43
  | .closing => 0x46
  | .break_ => 0x42
  | .trading => 0x54
  | .aOpening => 0x53
  | .aClosing => 0x4C
  | .aLargePackages => 0x44
  | .aDiscrete => 0x49
  | .aClosingPrice => 0x45
  | .aBidCollection => 0x41
  | .aTrades => 0x61
  | .aBidsBlocked => 0x62
  | .aBidsExcecute => 0x70
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TradingSessionId :=
  if byte = 0x4E then .unavailable
  else if byte = 0x4F then .opening
  else if byte = 0x43 then .closed
  else if byte = 0x46 then .closing
  else if byte = 0x42 then .break_
  else if byte = 0x54 then .trading
  else if byte = 0x53 then .aOpening
  else if byte = 0x4C then .aClosing
  else if byte = 0x44 then .aLargePackages
  else if byte = 0x49 then .aDiscrete
  else if byte = 0x45 then .aClosingPrice
  else if byte = 0x41 then .aBidCollection
  else if byte = 0x61 then .aTrades
  else if byte = 0x62 then .aBidsBlocked
  else .aBidsExcecute

def ofByte (byte : UInt8) : TradingSessionId :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TradingSessionId) : ofByte value.toByte = value := by
  cases value with
  | unavailable => decide
  | opening => decide
  | closed => decide
  | closing => decide
  | break_ => decide
  | trading => decide
  | aOpening => decide
  | aClosing => decide
  | aLargePackages => decide
  | aDiscrete => decide
  | aClosingPrice => decide
  | aBidCollection => decide
  | aTrades => decide
  | aBidsBlocked => decide
  | aBidsExcecute => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TradingSessionId) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TradingSessionId × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TradingSessionId) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TradingSessionId) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TradingSessionId) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TradingSessionId

/-- Trading Session Sub Id: one byte code -/
def TradingSessionSubId.codes : List UInt8 :=
  [0x4E, 0x4F, 0x43, 0x46, 0x42, 0x54, 0x53, 0x4C, 0x44, 0x49, 0x45, 0x41, 0x61, 0x62, 0x70]

inductive TradingSessionSubId where
  | unavailable -- Unavailable
  | opening -- Opening
  | closed -- Closed
  | closing -- Closing
  | break_ -- Break
  | trading -- Trading
  | aOpening -- A Opening
  | aClosing -- A Closing
  | aLargePackages -- A Large Packages
  | aDiscrete -- A Discrete
  | aClosingPrice -- A Closing Price
  | aBidCollection -- A Bid Collection
  | aTrades -- A Trades
  | aBidsBlocked -- A Bids Blocked
  | aBidsExcecute -- A Bids Excecute
  | unlisted (byte : { byte : UInt8 // byte ∉ TradingSessionSubId.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TradingSessionSubId

def toByte : TradingSessionSubId → UInt8
  | .unavailable => 0x4E
  | .opening => 0x4F
  | .closed => 0x43
  | .closing => 0x46
  | .break_ => 0x42
  | .trading => 0x54
  | .aOpening => 0x53
  | .aClosing => 0x4C
  | .aLargePackages => 0x44
  | .aDiscrete => 0x49
  | .aClosingPrice => 0x45
  | .aBidCollection => 0x41
  | .aTrades => 0x61
  | .aBidsBlocked => 0x62
  | .aBidsExcecute => 0x70
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TradingSessionSubId :=
  if byte = 0x4E then .unavailable
  else if byte = 0x4F then .opening
  else if byte = 0x43 then .closed
  else if byte = 0x46 then .closing
  else if byte = 0x42 then .break_
  else if byte = 0x54 then .trading
  else if byte = 0x53 then .aOpening
  else if byte = 0x4C then .aClosing
  else if byte = 0x44 then .aLargePackages
  else if byte = 0x49 then .aDiscrete
  else if byte = 0x45 then .aClosingPrice
  else if byte = 0x41 then .aBidCollection
  else if byte = 0x61 then .aTrades
  else if byte = 0x62 then .aBidsBlocked
  else .aBidsExcecute

def ofByte (byte : UInt8) : TradingSessionSubId :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TradingSessionSubId) : ofByte value.toByte = value := by
  cases value with
  | unavailable => decide
  | opening => decide
  | closed => decide
  | closing => decide
  | break_ => decide
  | trading => decide
  | aOpening => decide
  | aClosing => decide
  | aLargePackages => decide
  | aDiscrete => decide
  | aClosingPrice => decide
  | aBidCollection => decide
  | aTrades => decide
  | aBidsBlocked => decide
  | aBidsExcecute => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TradingSessionSubId) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TradingSessionSubId × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TradingSessionSubId) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TradingSessionSubId) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TradingSessionSubId) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TradingSessionSubId

/-- Market Data Packet Header: 16 bytes -/
structure MarketDataPacketHeader where
  msgSeqNum : BitVec 32
  msgSize : BitVec 16
  msgFlags : BitVec 16
  sendingTime : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataPacketHeader

def encode (message : MarketDataPacketHeader) : List UInt8 :=
  encodeUIntLE 4 message.msgSeqNum
    ++ (encodeUIntLE 2 message.msgSize
    ++ (encodeUIntLE 2 message.msgFlags
    ++ (encodeUIntLE 8 message.sendingTime)))

def decode (bytes : List UInt8) : Option (MarketDataPacketHeader × List UInt8) := do
  let (msgSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (msgSize, bytes) ← decodeUIntLE 2 bytes
  let (msgFlags, bytes) ← decodeUIntLE 2 bytes
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ msgSeqNum, msgSize, msgFlags, sendingTime }, bytes)

@[simp] theorem encode_length (message : MarketDataPacketHeader) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataPacketHeader) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataPacketHeader) (rest : List UInt8) :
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

end MarketDataPacketHeader

/-- Heartbeat Message: 0 bytes -/
structure HeartbeatMessage where
  deriving DecidableEq, Repr

namespace HeartbeatMessage

def encode (_ : HeartbeatMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (HeartbeatMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : HeartbeatMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : HeartbeatMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end HeartbeatMessage

/-- Settl Date 1: 4 bytes -/
structure SettlDate1 where
  year : BitVec 16
  month : BitVec 8
  day : BitVec 8
  deriving DecidableEq, Repr

namespace SettlDate1

def encode (message : SettlDate1) : List UInt8 :=
  encodeUIntLE 2 message.year
    ++ (encodeUInt 1 message.month
    ++ (encodeUInt 1 message.day))

def decode (bytes : List UInt8) : Option (SettlDate1 × List UInt8) := do
  let (year, bytes) ← decodeUIntLE 2 bytes
  let (month, bytes) ← decodeUInt 1 bytes
  let (day, bytes) ← decodeUInt 1 bytes
  pure ({ year, month, day }, bytes)

@[simp] theorem encode_length (message : SettlDate1) : (encode message).length = 4 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : SettlDate1) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SettlDate1) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SettlDate1

/-- Settl Date 2: 4 bytes -/
structure SettlDate2 where
  year : BitVec 16
  month : BitVec 8
  day : BitVec 8
  deriving DecidableEq, Repr

namespace SettlDate2

def encode (message : SettlDate2) : List UInt8 :=
  encodeUIntLE 2 message.year
    ++ (encodeUInt 1 message.month
    ++ (encodeUInt 1 message.day))

def decode (bytes : List UInt8) : Option (SettlDate2 × List UInt8) := do
  let (year, bytes) ← decodeUIntLE 2 bytes
  let (month, bytes) ← decodeUInt 1 bytes
  let (day, bytes) ← decodeUInt 1 bytes
  pure ({ year, month, day }, bytes)

@[simp] theorem encode_length (message : SettlDate2) : (encode message).length = 4 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : SettlDate2) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SettlDate2) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SettlDate2

/-- Encoded Security Desc -/
structure EncodedSecurityDesc where
  encodedSecurityDescData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace EncodedSecurityDesc

def encode (message : EncodedSecurityDesc) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.encodedSecurityDescData.val.length)
    ++ (encodeMany Byte.encode message.encodedSecurityDescData.val)

def decode (bytes : List UInt8) : Option (EncodedSecurityDesc × List UInt8) := do
  let (encodedSecurityDescLength, bytes) ← decodeUIntLE 2 bytes
  let (encodedSecurityDescData_, bytes) ← decodeMany Byte.decode encodedSecurityDescLength.toNat bytes
  if fits_encodedSecurityDescData : encodedSecurityDescData_.length < 256 ^ 2 then
    pure ({ encodedSecurityDescData := ⟨encodedSecurityDescData_, fits_encodedSecurityDescData⟩ }, bytes)
  else none

theorem encode_length_pos (message : EncodedSecurityDesc) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : EncodedSecurityDesc) : (encode message).length ≤ 65537 := by
  have bound_encodedSecurityDescData := message.encodedSecurityDescData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : EncodedSecurityDesc) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.encodedSecurityDescData.length_lt]
  rfl

end EncodedSecurityDesc

/-- Security Desc -/
structure SecurityDesc where
  securityDescData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace SecurityDesc

def encode (message : SecurityDesc) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.securityDescData.val.length)
    ++ (encodeMany Byte.encode message.securityDescData.val)

def decode (bytes : List UInt8) : Option (SecurityDesc × List UInt8) := do
  let (securityDescLength, bytes) ← decodeUIntLE 2 bytes
  let (securityDescData_, bytes) ← decodeMany Byte.decode securityDescLength.toNat bytes
  if fits_securityDescData : securityDescData_.length < 256 ^ 2 then
    pure ({ securityDescData := ⟨securityDescData_, fits_securityDescData⟩ }, bytes)
  else none

theorem encode_length_pos (message : SecurityDesc) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecurityDesc) : (encode message).length ≤ 65537 := by
  have bound_securityDescData := message.securityDescData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : SecurityDesc) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.securityDescData.length_lt]
  rfl

end SecurityDesc

/-- Encoded Short Security Desc -/
structure EncodedShortSecurityDesc where
  encodedShortSecurityDescData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace EncodedShortSecurityDesc

def encode (message : EncodedShortSecurityDesc) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.encodedShortSecurityDescData.val.length)
    ++ (encodeMany Byte.encode message.encodedShortSecurityDescData.val)

def decode (bytes : List UInt8) : Option (EncodedShortSecurityDesc × List UInt8) := do
  let (encodedShortSecurityDescLength, bytes) ← decodeUIntLE 2 bytes
  let (encodedShortSecurityDescData_, bytes) ← decodeMany Byte.decode encodedShortSecurityDescLength.toNat bytes
  if fits_encodedShortSecurityDescData : encodedShortSecurityDescData_.length < 256 ^ 2 then
    pure ({ encodedShortSecurityDescData := ⟨encodedShortSecurityDescData_, fits_encodedShortSecurityDescData⟩ }, bytes)
  else none

theorem encode_length_pos (message : EncodedShortSecurityDesc) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : EncodedShortSecurityDesc) : (encode message).length ≤ 65537 := by
  have bound_encodedShortSecurityDescData := message.encodedShortSecurityDescData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : EncodedShortSecurityDesc) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.encodedShortSecurityDescData.length_lt]
  rfl

end EncodedShortSecurityDesc

/-- Security Definition Message -/
structure SecurityDefinitionMessage where
  totNumReports : BitVec 32
  board : Alpha 4
  symbol : Alpha 12
  tradingSessionId : TradingSessionId
  tradingSessionSubId : TradingSessionSubId
  securityType : Alpha 6
  roundLot : BitVec 32
  lotDivider : BitVec 16
  pricePrecision : BitVec 8
  minPriceIncrement : BitVec 64
  currency : Alpha 4
  faceValue : BitVec 64
  settlCurrency : Alpha 4
  settlDate1 : SettlDate1
  settlDate2 : SettlDate2
  settlType : Alpha 12
  baseSwapPx : BitVec 64
  marketSegmentId : Alpha 1
  lowLimitPx : BitVec 64
  highLimitPx : BitVec 64
  secStatus : Alpha 1
  encodedSecurityDesc : EncodedSecurityDesc
  securityDesc : SecurityDesc
  encodedShortSecurityDesc : EncodedShortSecurityDesc
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessage

def encode (message : SecurityDefinitionMessage) : List UInt8 :=
  encodeUIntLE 4 message.totNumReports
    ++ (Alpha.encode message.board
    ++ (Alpha.encode message.symbol
    ++ (TradingSessionId.encode message.tradingSessionId
    ++ (TradingSessionSubId.encode message.tradingSessionSubId
    ++ (Alpha.encode message.securityType
    ++ (encodeUIntLE 4 message.roundLot
    ++ (encodeUIntLE 2 message.lotDivider
    ++ (encodeUInt 1 message.pricePrecision
    ++ (encodeUIntLE 8 message.minPriceIncrement
    ++ (Alpha.encode message.currency
    ++ (encodeUIntLE 8 message.faceValue
    ++ (Alpha.encode message.settlCurrency
    ++ (SettlDate1.encode message.settlDate1
    ++ (SettlDate2.encode message.settlDate2
    ++ (Alpha.encode message.settlType
    ++ (encodeUIntLE 8 message.baseSwapPx
    ++ (Alpha.encode message.marketSegmentId
    ++ (encodeUIntLE 8 message.lowLimitPx
    ++ (encodeUIntLE 8 message.highLimitPx
    ++ (Alpha.encode message.secStatus
    ++ (EncodedSecurityDesc.encode message.encodedSecurityDesc
    ++ (SecurityDesc.encode message.securityDesc
    ++ (EncodedShortSecurityDesc.encode message.encodedShortSecurityDesc)))))))))))))))))))))))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessage × List UInt8) := do
  let (totNumReports, bytes) ← decodeUIntLE 4 bytes
  let (board, bytes) ← Alpha.decode 4 bytes
  let (symbol, bytes) ← Alpha.decode 12 bytes
  let (tradingSessionId, bytes) ← TradingSessionId.decode bytes
  let (tradingSessionSubId, bytes) ← TradingSessionSubId.decode bytes
  let (securityType, bytes) ← Alpha.decode 6 bytes
  let (roundLot, bytes) ← decodeUIntLE 4 bytes
  let (lotDivider, bytes) ← decodeUIntLE 2 bytes
  let (pricePrecision, bytes) ← decodeUInt 1 bytes
  let (minPriceIncrement, bytes) ← decodeUIntLE 8 bytes
  let (currency, bytes) ← Alpha.decode 4 bytes
  let (faceValue, bytes) ← decodeUIntLE 8 bytes
  let (settlCurrency, bytes) ← Alpha.decode 4 bytes
  let (settlDate1, bytes) ← SettlDate1.decode bytes
  let (settlDate2, bytes) ← SettlDate2.decode bytes
  let (settlType, bytes) ← Alpha.decode 12 bytes
  let (baseSwapPx, bytes) ← decodeUIntLE 8 bytes
  let (marketSegmentId, bytes) ← Alpha.decode 1 bytes
  let (lowLimitPx, bytes) ← decodeUIntLE 8 bytes
  let (highLimitPx, bytes) ← decodeUIntLE 8 bytes
  let (secStatus, bytes) ← Alpha.decode 1 bytes
  let (encodedSecurityDesc, bytes) ← EncodedSecurityDesc.decode bytes
  let (securityDesc, bytes) ← SecurityDesc.decode bytes
  let (encodedShortSecurityDesc, bytes) ← EncodedShortSecurityDesc.decode bytes
  pure ({ totNumReports, board, symbol, tradingSessionId, tradingSessionSubId, securityType, roundLot, lotDivider, pricePrecision, minPriceIncrement, currency, faceValue, settlCurrency, settlDate1, settlDate2, settlType, baseSwapPx, marketSegmentId, lowLimitPx, highLimitPx, secStatus, encodedSecurityDesc, securityDesc, encodedShortSecurityDesc }, bytes)

theorem encode_length_pos (message : SecurityDefinitionMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecurityDefinitionMessage) : (encode message).length ≤ 196716 := by
  have bound_encodedSecurityDesc := EncodedSecurityDesc.encode_length_le message.encodedSecurityDesc
  have bound_securityDesc := SecurityDesc.encode_length_le message.securityDesc
  have bound_encodedShortSecurityDesc := EncodedShortSecurityDesc.encode_length_le message.encodedShortSecurityDesc
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, Alpha.encode_length, TradingSessionId.encode_length, TradingSessionSubId.encode_length, encodeUInt_length, SettlDate1.encode_length, SettlDate2.encode_length]
  omega

@[simp] theorem decode_encode (message : SecurityDefinitionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TradingSessionId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TradingSessionSubId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SettlDate1.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SettlDate2.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, EncodedSecurityDesc.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SecurityDesc.decode_encode, some_bind]
  dsimp only
  rw [EncodedShortSecurityDesc.decode_encode, some_bind]
  rfl

end SecurityDefinitionMessage

/-- Any Payload, selected by Template Id -/
inductive Payload where
  | heartbeatMessage (message : HeartbeatMessage) -- 1
  | securityDefinitionMessage (message : SecurityDefinitionMessage) -- 8
  deriving DecidableEq, Repr

namespace Payload

/-- The Template Id each message is sent under -/
def tag : Payload → BitVec 16
  | .heartbeatMessage _ => 1
  | .securityDefinitionMessage _ => 8

def encode : Payload → List UInt8
  | .heartbeatMessage message => HeartbeatMessage.encode message
  | .securityDefinitionMessage message => SecurityDefinitionMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 196716 := by
  cases message with
  | heartbeatMessage inner =>
    simp only [encode, HeartbeatMessage.encode_length]
    omega
  | securityDefinitionMessage inner =>
    have bound_inner := SecurityDefinitionMessage.encode_length_le inner
    simp only [encode]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 1 then (HeartbeatMessage.decode bytes).map fun (message, rest) => (.heartbeatMessage message, rest)
  else if tag = 8 then (SecurityDefinitionMessage.decode bytes).map fun (message, rest) => (.securityDefinitionMessage message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Message -/
structure Message where
  blockLength : BitVec 16
  schemaId : BitVec 16
  version : BitVec 16
  payload : Payload
  deriving DecidableEq, Repr

namespace Message

def encode (message : Message) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (Payload.tag message.payload)
    ++ (encodeUIntLE 2 message.schemaId
    ++ (encodeUIntLE 2 message.version
    ++ (Payload.encode message.payload))))

def decode (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (templateId, bytes) ← decodeUIntLE 2 bytes
  let (schemaId, bytes) ← decodeUIntLE 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  let (payload, bytes) ← Payload.decode templateId bytes
  pure ({ blockLength, schemaId, version, payload }, bytes)

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Message) : (encode message).length ≤ 196724 := by
  unfold encode
  cases message.payload with
  | heartbeatMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, HeartbeatMessage.encode_length]
    omega
  | securityDefinitionMessage inner =>
    have bound_inner := SecurityDefinitionMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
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
  rw [Payload.decode_encode, some_bind]
  rfl

end Message

/-- Udp Packet -/
structure UdpPacket where
  marketDataPacketHeader : MarketDataPacketHeader
  message : List Message
  deriving DecidableEq, Repr

namespace UdpPacket

def encode (message : UdpPacket) : List UInt8 :=
  MarketDataPacketHeader.encode message.marketDataPacketHeader
    ++ (encodeMany Message.encode message.message)

def decode (bytes : List UInt8) : Option UdpPacket := do
  let (marketDataPacketHeader, bytes) ← MarketDataPacketHeader.decode bytes
  let message ← decodeAll Message.decode bytes.length bytes
  pure { marketDataPacketHeader, message }

theorem encode_length_pos (message : UdpPacket) : (encode message).length > 0 := by
  unfold encode
  simp only [MarketDataPacketHeader.encode_length, List.length_append]
  omega

theorem decode_encode (message : UdpPacket) : decode (encode message) = some message := by
  unfold decode encode
  rw [MarketDataPacketHeader.decode_encode, some_bind]
  dsimp only
  rw [decodeAll_encodeMany Message.encode Message.decode Message.decode_encode Message.encode_length_pos message.message _ (encodeMany_length_ge Message.encode Message.encode_length_pos message.message), some_bind]
  rfl

end UdpPacket

end Omi.MoexAstsInstrumentdefinitionsSimbaV113
