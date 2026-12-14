import Wire

/-!
# Bitnomial Pricefeed v4

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Btp Message's Body Length is written from its body but not checked on decode, since the body
has no bound the prefix must fit; the body is read by its content

License: MIT No Attribution
-/

namespace Omi.BitnomialBitnomialexchangePricefeedBtpV4

/-- Taker Side: one byte code -/
def TakerSide.codes : List UInt8 :=
  [0x42, 0x41]

inductive TakerSide where
  | bid -- Bid
  | ask -- Ask
  | unlisted (byte : { byte : UInt8 // byte ∉ TakerSide.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TakerSide

def toByte : TakerSide → UInt8
  | .bid => 0x42
  | .ask => 0x41
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TakerSide :=
  if byte = 0x42 then .bid
  else .ask

def ofByte (byte : UInt8) : TakerSide :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TakerSide) : ofByte value.toByte = value := by
  cases value with
  | bid => decide
  | ask => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TakerSide) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TakerSide × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TakerSide) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TakerSide) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TakerSide) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TakerSide

/-- Side: one byte code -/
def Side.codes : List UInt8 :=
  [0x42, 0x41]

inductive Side where
  | bid -- Bid
  | ask -- Ask
  | unlisted (byte : { byte : UInt8 // byte ∉ Side.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Side

def toByte : Side → UInt8
  | .bid => 0x42
  | .ask => 0x41
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Side :=
  if byte = 0x42 then .bid
  else .ask

def ofByte (byte : UInt8) : Side :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Side) : ofByte value.toByte = value := by
  cases value with
  | bid => decide
  | ask => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Side) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Side × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Side) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Side) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Side) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Side

/-- Market State: one byte code -/
def MarketState.codes : List UInt8 :=
  [0x4F, 0x48, 0x43]

inductive MarketState where
  | open_ -- Open
  | halt -- Halt
  | close -- Close
  | unlisted (byte : { byte : UInt8 // byte ∉ MarketState.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MarketState

def toByte : MarketState → UInt8
  | .open_ => 0x4F
  | .halt => 0x48
  | .close => 0x43
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MarketState :=
  if byte = 0x4F then .open_
  else if byte = 0x48 then .halt
  else .close

def ofByte (byte : UInt8) : MarketState :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MarketState) : ofByte value.toByte = value := by
  cases value with
  | open_ => decide
  | halt => decide
  | close => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MarketState) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MarketState × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MarketState) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MarketState) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MarketState) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MarketState

/-- Product Ids: 8 bytes -/
structure ProductIdsEntry where
  productIds : BitVec 64
  deriving DecidableEq, Repr

namespace ProductIdsEntry

def encode (message : ProductIdsEntry) : List UInt8 :=
  encodeUIntLE 8 message.productIds

def decode (bytes : List UInt8) : Option (ProductIdsEntry × List UInt8) := do
  let (productIds, bytes) ← decodeUIntLE 8 bytes
  pure ({ productIds }, bytes)

@[simp] theorem encode_length (message : ProductIdsEntry) : (encode message).length = 8 := by
  unfold encode
  simp only [encodeUIntLE_length]

theorem encode_length_pos (message : ProductIdsEntry) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ProductIdsEntry) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ProductIdsEntry

/-- Subscribe -/
structure Subscribe where
  productIds : Bounded 4 ProductIdsEntry
  deriving DecidableEq, Repr

namespace Subscribe

def encode (message : Subscribe) : List UInt8 :=
  encodeUIntLE 4 (BitVec.ofNat (8 * 4) message.productIds.val.length)
    ++ (encodeMany ProductIdsEntry.encode message.productIds.val)

def decode (bytes : List UInt8) : Option (Subscribe × List UInt8) := do
  let (productCount, bytes) ← decodeUIntLE 4 bytes
  let (productIds_, bytes) ← decodeMany ProductIdsEntry.decode productCount.toNat bytes
  if fits_productIds : productIds_.length < 256 ^ 4 then
    pure ({ productIds := ⟨productIds_, fits_productIds⟩ }, bytes)
  else none

theorem encode_length_pos (message : Subscribe) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Subscribe) : (encode message).length ≤ 34359738364 := by
  have bound_productIds := message.productIds.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const ProductIdsEntry.encode 8 ProductIdsEntry.encode_length]
  omega

@[simp] theorem decode_encode (message : Subscribe) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 4 ProductIdsEntry.encode ProductIdsEntry.decode ProductIdsEntry.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.productIds.length_lt]
  rfl

end Subscribe

/-- Unsubscribe -/
structure Unsubscribe where
  productIds : Bounded 4 ProductIdsEntry
  deriving DecidableEq, Repr

namespace Unsubscribe

def encode (message : Unsubscribe) : List UInt8 :=
  encodeUIntLE 4 (BitVec.ofNat (8 * 4) message.productIds.val.length)
    ++ (encodeMany ProductIdsEntry.encode message.productIds.val)

def decode (bytes : List UInt8) : Option (Unsubscribe × List UInt8) := do
  let (productCount, bytes) ← decodeUIntLE 4 bytes
  let (productIds_, bytes) ← decodeMany ProductIdsEntry.decode productCount.toNat bytes
  if fits_productIds : productIds_.length < 256 ^ 4 then
    pure ({ productIds := ⟨productIds_, fits_productIds⟩ }, bytes)
  else none

theorem encode_length_pos (message : Unsubscribe) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Unsubscribe) : (encode message).length ≤ 34359738364 := by
  have bound_productIds := message.productIds.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const ProductIdsEntry.encode 8 ProductIdsEntry.encode_length]
  omega

@[simp] theorem decode_encode (message : Unsubscribe) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 4 ProductIdsEntry.encode ProductIdsEntry.decode ProductIdsEntry.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.productIds.length_lt]
  rfl

end Unsubscribe

/-- Subscribe All: 0 bytes -/
structure SubscribeAll where
  deriving DecidableEq, Repr

namespace SubscribeAll

def encode (_ : SubscribeAll) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (SubscribeAll × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : SubscribeAll) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : SubscribeAll) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end SubscribeAll

/-- List Products Request: 8 bytes -/
structure ListProductsRequest where
  listProductsId : BitVec 64
  deriving DecidableEq, Repr

namespace ListProductsRequest

def encode (message : ListProductsRequest) : List UInt8 :=
  encodeUIntLE 8 message.listProductsId

def decode (bytes : List UInt8) : Option (ListProductsRequest × List UInt8) := do
  let (listProductsId, bytes) ← decodeUIntLE 8 bytes
  pure ({ listProductsId }, bytes)

@[simp] theorem encode_length (message : ListProductsRequest) : (encode message).length = 8 := by
  unfold encode
  simp only [encodeUIntLE_length]

theorem encode_length_pos (message : ListProductsRequest) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ListProductsRequest) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ListProductsRequest

/-- Product Listing: 16 bytes -/
structure ProductListing where
  listProductsId : BitVec 64
  productId : BitVec 64
  deriving DecidableEq, Repr

namespace ProductListing

def encode (message : ProductListing) : List UInt8 :=
  encodeUIntLE 8 message.listProductsId
    ++ (encodeUIntLE 8 message.productId)

def decode (bytes : List UInt8) : Option (ProductListing × List UInt8) := do
  let (listProductsId, bytes) ← decodeUIntLE 8 bytes
  let (productId, bytes) ← decodeUIntLE 8 bytes
  pure ({ listProductsId, productId }, bytes)

@[simp] theorem encode_length (message : ProductListing) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : ProductListing) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ProductListing) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ProductListing

/-- Product Listing End: 12 bytes -/
structure ProductListingEnd where
  listProductsId : BitVec 64
  productCount : BitVec 32
  deriving DecidableEq, Repr

namespace ProductListingEnd

def encode (message : ProductListingEnd) : List UInt8 :=
  encodeUIntLE 8 message.listProductsId
    ++ (encodeUIntLE 4 message.productCount)

def decode (bytes : List UInt8) : Option (ProductListingEnd × List UInt8) := do
  let (listProductsId, bytes) ← decodeUIntLE 8 bytes
  let (productCount, bytes) ← decodeUIntLE 4 bytes
  pure ({ listProductsId, productCount }, bytes)

@[simp] theorem encode_length (message : ProductListingEnd) : (encode message).length = 12 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : ProductListingEnd) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ProductListingEnd) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ProductListingEnd

/-- Trade: 29 bytes -/
structure Trade where
  ackId : BitVec 64
  productId : BitVec 64
  takerSide : TakerSide
  price : BitVec 64
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace Trade

def encode (message : Trade) : List UInt8 :=
  encodeUIntLE 8 message.ackId
    ++ (encodeUIntLE 8 message.productId
    ++ (TakerSide.encode message.takerSide
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 4 message.quantity))))

def decode (bytes : List UInt8) : Option (Trade × List UInt8) := do
  let (ackId, bytes) ← decodeUIntLE 8 bytes
  let (productId, bytes) ← decodeUIntLE 8 bytes
  let (takerSide, bytes) ← TakerSide.decode bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ ackId, productId, takerSide, price, quantity }, bytes)

@[simp] theorem encode_length (message : Trade) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, TakerSide.encode_length]

theorem encode_length_pos (message : Trade) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Trade) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TakerSide.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end Trade

/-- Level: 29 bytes -/
structure Level where
  ackId : BitVec 64
  productId : BitVec 64
  side : Side
  price : BitVec 64
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace Level

def encode (message : Level) : List UInt8 :=
  encodeUIntLE 8 message.ackId
    ++ (encodeUIntLE 8 message.productId
    ++ (Side.encode message.side
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 4 message.quantity))))

def decode (bytes : List UInt8) : Option (Level × List UInt8) := do
  let (ackId, bytes) ← decodeUIntLE 8 bytes
  let (productId, bytes) ← decodeUIntLE 8 bytes
  let (side, bytes) ← Side.decode bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ ackId, productId, side, price, quantity }, bytes)

@[simp] theorem encode_length (message : Level) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Side.encode_length]

theorem encode_length_pos (message : Level) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Level) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Side.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end Level

/-- Bid Levels: 12 bytes -/
structure BidLevels where
  price : BitVec 64
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace BidLevels

def encode (message : BidLevels) : List UInt8 :=
  encodeUIntLE 8 message.price
    ++ (encodeUIntLE 4 message.quantity)

def decode (bytes : List UInt8) : Option (BidLevels × List UInt8) := do
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ price, quantity }, bytes)

@[simp] theorem encode_length (message : BidLevels) : (encode message).length = 12 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : BidLevels) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BidLevels) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end BidLevels

/-- Ask Levels: 12 bytes -/
structure AskLevels where
  price : BitVec 64
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace AskLevels

def encode (message : AskLevels) : List UInt8 :=
  encodeUIntLE 8 message.price
    ++ (encodeUIntLE 4 message.quantity)

def decode (bytes : List UInt8) : Option (AskLevels × List UInt8) := do
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ price, quantity }, bytes)

@[simp] theorem encode_length (message : AskLevels) : (encode message).length = 12 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : AskLevels) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : AskLevels) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end AskLevels

/-- Book -/
structure Book where
  lastAckId : BitVec 64
  productId : BitVec 64
  bidLevels : Sized 4 BidLevels.encode
  askLevels : Sized 4 AskLevels.encode
  deriving DecidableEq, Repr

namespace Book

def encode (message : Book) : List UInt8 :=
  encodeUIntLE 8 message.lastAckId
    ++ (encodeUIntLE 8 message.productId
    ++ (encodeUIntLE 4 (BitVec.ofNat (8 * 4) (encodeMany BidLevels.encode message.bidLevels.val).length)
    ++ (encodeMany BidLevels.encode message.bidLevels.val
    ++ (encodeUIntLE 4 (BitVec.ofNat (8 * 4) (encodeMany AskLevels.encode message.askLevels.val).length)
    ++ (encodeMany AskLevels.encode message.askLevels.val)))))

def decode (bytes : List UInt8) : Option (Book × List UInt8) := do
  let (lastAckId, bytes) ← decodeUIntLE 8 bytes
  let (productId, bytes) ← decodeUIntLE 8 bytes
  let (bidsLength, bytes) ← decodeUIntLE 4 bytes
  let (bidLevels_, bytes) ← decodeSized BidLevels.decode bidsLength.toNat bytes
  let (asksLength, bytes) ← decodeUIntLE 4 bytes
  let (askLevels_, bytes) ← decodeSized AskLevels.decode asksLength.toNat bytes
  if fits_bidLevels : (encodeMany BidLevels.encode bidLevels_).length < 256 ^ 4 then
    if fits_askLevels : (encodeMany AskLevels.encode askLevels_).length < 256 ^ 4 then
      pure ({ lastAckId, productId, bidLevels := ⟨bidLevels_, fits_bidLevels⟩, askLevels := ⟨askLevels_, fits_askLevels⟩ }, bytes)
    else none
  else none

theorem encode_length_pos (message : Book) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Book) : (encode message).length ≤ 8589934614 := by
  have bound_bidLevels := message.bidLevels.length_lt
  have bound_askLevels := message.askLevels.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : Book) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeSized_encodeMany 4 BidLevels.encode BidLevels.decode BidLevels.decode_encode BidLevels.encode_length_pos, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeSized_encodeMany 4 AskLevels.encode AskLevels.decode AskLevels.decode_encode AskLevels.encode_length_pos, some_bind]
  dsimp only
  rw [dite_eq_left message.bidLevels.length_lt, dite_eq_left message.askLevels.length_lt]
  rfl

end Book

/-- Block Trade: 28 bytes -/
structure BlockTrade where
  ackId : BitVec 64
  productId : BitVec 64
  price : BitVec 64
  quantity : BitVec 32
  deriving DecidableEq, Repr

namespace BlockTrade

def encode (message : BlockTrade) : List UInt8 :=
  encodeUIntLE 8 message.ackId
    ++ (encodeUIntLE 8 message.productId
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 4 message.quantity)))

def decode (bytes : List UInt8) : Option (BlockTrade × List UInt8) := do
  let (ackId, bytes) ← decodeUIntLE 8 bytes
  let (productId, bytes) ← decodeUIntLE 8 bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (quantity, bytes) ← decodeUIntLE 4 bytes
  pure ({ ackId, productId, price, quantity }, bytes)

@[simp] theorem encode_length (message : BlockTrade) : (encode message).length = 28 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : BlockTrade) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BlockTrade) (rest : List UInt8) :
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

end BlockTrade

/-- Any Pricefeed Message, selected by Pricefeed Message Type -/
inductive PricefeedMessage where
  | subscribe (message : Subscribe) -- "S" 0x53
  | unsubscribe (message : Unsubscribe) -- "U" 0x55
  | subscribeAll (message : SubscribeAll) -- "A" 0x41
  | listProductsRequest (message : ListProductsRequest) -- "Q" 0x51
  | productListing (message : ProductListing) -- "P" 0x50
  | productListingEnd (message : ProductListingEnd) -- "E" 0x45
  | trade (message : Trade) -- "T" 0x54
  | level (message : Level) -- "L" 0x4C
  | book (message : Book) -- "B" 0x42
  | blockTrade (message : BlockTrade) -- "X" 0x58
  deriving DecidableEq, Repr

namespace PricefeedMessage

/-- The Pricefeed Message Type each message is sent under -/
def tag : PricefeedMessage → BitVec 8
  | .subscribe _ => 83
  | .unsubscribe _ => 85
  | .subscribeAll _ => 65
  | .listProductsRequest _ => 81
  | .productListing _ => 80
  | .productListingEnd _ => 69
  | .trade _ => 84
  | .level _ => 76
  | .book _ => 66
  | .blockTrade _ => 88

def encode : PricefeedMessage → List UInt8
  | .subscribe message => Subscribe.encode message
  | .unsubscribe message => Unsubscribe.encode message
  | .subscribeAll message => SubscribeAll.encode message
  | .listProductsRequest message => ListProductsRequest.encode message
  | .productListing message => ProductListing.encode message
  | .productListingEnd message => ProductListingEnd.encode message
  | .trade message => Trade.encode message
  | .level message => Level.encode message
  | .book message => Book.encode message
  | .blockTrade message => BlockTrade.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : PricefeedMessage) : (encode message).length ≤ 34359738364 := by
  cases message with
  | subscribe inner =>
    have bound_inner := Subscribe.encode_length_le inner
    simp only [encode]
    omega
  | unsubscribe inner =>
    have bound_inner := Unsubscribe.encode_length_le inner
    simp only [encode]
    omega
  | subscribeAll inner =>
    simp only [encode, SubscribeAll.encode_length]
    omega
  | listProductsRequest inner =>
    simp only [encode, ListProductsRequest.encode_length]
    omega
  | productListing inner =>
    simp only [encode, ProductListing.encode_length]
    omega
  | productListingEnd inner =>
    simp only [encode, ProductListingEnd.encode_length]
    omega
  | trade inner =>
    simp only [encode, Trade.encode_length]
    omega
  | level inner =>
    simp only [encode, Level.encode_length]
    omega
  | book inner =>
    have bound_inner := Book.encode_length_le inner
    simp only [encode]
    omega
  | blockTrade inner =>
    simp only [encode, BlockTrade.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (PricefeedMessage × List UInt8) :=
  if tag = 83 then (Subscribe.decode bytes).map fun (message, rest) => (.subscribe message, rest)
  else if tag = 85 then (Unsubscribe.decode bytes).map fun (message, rest) => (.unsubscribe message, rest)
  else if tag = 65 then (SubscribeAll.decode bytes).map fun (message, rest) => (.subscribeAll message, rest)
  else if tag = 81 then (ListProductsRequest.decode bytes).map fun (message, rest) => (.listProductsRequest message, rest)
  else if tag = 80 then (ProductListing.decode bytes).map fun (message, rest) => (.productListing message, rest)
  else if tag = 69 then (ProductListingEnd.decode bytes).map fun (message, rest) => (.productListingEnd message, rest)
  else if tag = 84 then (Trade.decode bytes).map fun (message, rest) => (.trade message, rest)
  else if tag = 76 then (Level.decode bytes).map fun (message, rest) => (.level message, rest)
  else if tag = 66 then (Book.decode bytes).map fun (message, rest) => (.book message, rest)
  else if tag = 88 then (BlockTrade.decode bytes).map fun (message, rest) => (.blockTrade message, rest)
  else none

@[simp] theorem decode_encode (message : PricefeedMessage) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end PricefeedMessage

/-- Pricefeed Body -/
structure PricefeedBody where
  pricefeedMessage : PricefeedMessage
  deriving DecidableEq, Repr

namespace PricefeedBody

def encode (message : PricefeedBody) : List UInt8 :=
  encodeUInt 1 (PricefeedMessage.tag message.pricefeedMessage)
    ++ (PricefeedMessage.encode message.pricefeedMessage)

def decode (bytes : List UInt8) : Option (PricefeedBody × List UInt8) := do
  let (pricefeedMessageType, bytes) ← decodeUInt 1 bytes
  let (pricefeedMessage, bytes) ← PricefeedMessage.decode pricefeedMessageType bytes
  pure ({ pricefeedMessage }, bytes)

theorem encode_length_pos (message : PricefeedBody) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : PricefeedBody) : (encode message).length ≤ 34359738365 := by
  unfold encode
  cases message.pricefeedMessage with
  | subscribe inner =>
    have bound_inner := Subscribe.encode_length_le inner
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length]
    omega
  | unsubscribe inner =>
    have bound_inner := Unsubscribe.encode_length_le inner
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length]
    omega
  | subscribeAll inner =>
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length, SubscribeAll.encode_length]
    omega
  | listProductsRequest inner =>
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length, ListProductsRequest.encode_length]
    omega
  | productListing inner =>
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length, ProductListing.encode_length]
    omega
  | productListingEnd inner =>
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length, ProductListingEnd.encode_length]
    omega
  | trade inner =>
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length, Trade.encode_length]
    omega
  | level inner =>
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length, Level.encode_length]
    omega
  | book inner =>
    have bound_inner := Book.encode_length_le inner
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length]
    omega
  | blockTrade inner =>
    simp only [PricefeedMessage.encode, List.length_append, encodeUInt_length, BlockTrade.encode_length]
    omega

@[simp] theorem decode_encode (message : PricefeedBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [PricefeedMessage.decode_encode, some_bind]
  rfl

end PricefeedBody

/-- Login Request: 41 bytes -/
structure LoginRequest where
  connectionId : BitVec 64
  authToken : Alpha 32
  heartbeatInterval : BitVec 8
  deriving DecidableEq, Repr

namespace LoginRequest

def encode (message : LoginRequest) : List UInt8 :=
  encodeUIntLE 8 message.connectionId
    ++ (Alpha.encode message.authToken
    ++ (encodeUInt 1 message.heartbeatInterval))

def decode (bytes : List UInt8) : Option (LoginRequest × List UInt8) := do
  let (connectionId, bytes) ← decodeUIntLE 8 bytes
  let (authToken, bytes) ← Alpha.decode 32 bytes
  let (heartbeatInterval, bytes) ← decodeUInt 1 bytes
  pure ({ connectionId, authToken, heartbeatInterval }, bytes)

@[simp] theorem encode_length (message : LoginRequest) : (encode message).length = 41 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : LoginRequest) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : LoginRequest) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end LoginRequest

/-- Logout Request: 1 bytes -/
structure LogoutRequest where
  persistOrders : Alpha 1
  deriving DecidableEq, Repr

namespace LogoutRequest

def encode (message : LogoutRequest) : List UInt8 :=
  Alpha.encode message.persistOrders

def decode (bytes : List UInt8) : Option (LogoutRequest × List UInt8) := do
  let (persistOrders, bytes) ← Alpha.decode 1 bytes
  pure ({ persistOrders }, bytes)

@[simp] theorem encode_length (message : LogoutRequest) : (encode message).length = 1 := by
  unfold encode
  simp only [Alpha.encode_length]

theorem encode_length_pos (message : LogoutRequest) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : LogoutRequest) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [Alpha.decode_encode, some_bind]
  rfl

end LogoutRequest

/-- Login Logout Ack: 0 bytes -/
structure LoginLogoutAck where
  deriving DecidableEq, Repr

namespace LoginLogoutAck

def encode (_ : LoginLogoutAck) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (LoginLogoutAck × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : LoginLogoutAck) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : LoginLogoutAck) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end LoginLogoutAck

/-- Login Logout Reject: 1 bytes -/
structure LoginLogoutReject where
  rejectReason : BitVec 8
  deriving DecidableEq, Repr

namespace LoginLogoutReject

def encode (message : LoginLogoutReject) : List UInt8 :=
  encodeUInt 1 message.rejectReason

def decode (bytes : List UInt8) : Option (LoginLogoutReject × List UInt8) := do
  let (rejectReason, bytes) ← decodeUInt 1 bytes
  pure ({ rejectReason }, bytes)

@[simp] theorem encode_length (message : LoginLogoutReject) : (encode message).length = 1 := by
  unfold encode
  simp only [encodeUInt_length]

theorem encode_length_pos (message : LoginLogoutReject) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : LoginLogoutReject) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end LoginLogoutReject

/-- Any Login Message, selected by Login Message Type -/
inductive LoginMessage where
  | loginRequest (message : LoginRequest) -- "L" 0x4C
  | logoutRequest (message : LogoutRequest) -- "K" 0x4B
  | loginLogoutAck (message : LoginLogoutAck) -- "A" 0x41
  | loginLogoutReject (message : LoginLogoutReject) -- "R" 0x52
  deriving DecidableEq, Repr

namespace LoginMessage

/-- The Login Message Type each message is sent under -/
def tag : LoginMessage → BitVec 8
  | .loginRequest _ => 76
  | .logoutRequest _ => 75
  | .loginLogoutAck _ => 65
  | .loginLogoutReject _ => 82

def encode : LoginMessage → List UInt8
  | .loginRequest message => LoginRequest.encode message
  | .logoutRequest message => LogoutRequest.encode message
  | .loginLogoutAck message => LoginLogoutAck.encode message
  | .loginLogoutReject message => LoginLogoutReject.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : LoginMessage) : (encode message).length ≤ 41 := by
  cases message with
  | loginRequest inner =>
    simp only [encode, LoginRequest.encode_length]
    omega
  | logoutRequest inner =>
    simp only [encode, LogoutRequest.encode_length]
    omega
  | loginLogoutAck inner =>
    simp only [encode, LoginLogoutAck.encode_length]
    omega
  | loginLogoutReject inner =>
    simp only [encode, LoginLogoutReject.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (LoginMessage × List UInt8) :=
  if tag = 76 then (LoginRequest.decode bytes).map fun (message, rest) => (.loginRequest message, rest)
  else if tag = 75 then (LogoutRequest.decode bytes).map fun (message, rest) => (.logoutRequest message, rest)
  else if tag = 65 then (LoginLogoutAck.decode bytes).map fun (message, rest) => (.loginLogoutAck message, rest)
  else if tag = 82 then (LoginLogoutReject.decode bytes).map fun (message, rest) => (.loginLogoutReject message, rest)
  else none

@[simp] theorem decode_encode (message : LoginMessage) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end LoginMessage

/-- Login Body -/
structure LoginBody where
  loginMessage : LoginMessage
  deriving DecidableEq, Repr

namespace LoginBody

def encode (message : LoginBody) : List UInt8 :=
  encodeUInt 1 (LoginMessage.tag message.loginMessage)
    ++ (LoginMessage.encode message.loginMessage)

def decode (bytes : List UInt8) : Option (LoginBody × List UInt8) := do
  let (loginMessageType, bytes) ← decodeUInt 1 bytes
  let (loginMessage, bytes) ← LoginMessage.decode loginMessageType bytes
  pure ({ loginMessage }, bytes)

theorem encode_length_pos (message : LoginBody) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LoginBody) : (encode message).length ≤ 42 := by
  unfold encode
  cases message.loginMessage with
  | loginRequest inner =>
    simp only [LoginMessage.encode, List.length_append, encodeUInt_length, LoginRequest.encode_length]
    omega
  | logoutRequest inner =>
    simp only [LoginMessage.encode, List.length_append, encodeUInt_length, LogoutRequest.encode_length]
    omega
  | loginLogoutAck inner =>
    simp only [LoginMessage.encode, List.length_append, encodeUInt_length, LoginLogoutAck.encode_length]
    omega
  | loginLogoutReject inner =>
    simp only [LoginMessage.encode, List.length_append, encodeUInt_length, LoginLogoutReject.encode_length]
    omega

@[simp] theorem decode_encode (message : LoginBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [LoginMessage.decode_encode, some_bind]
  rfl

end LoginBody

/-- Market State Message: 17 bytes -/
structure MarketStateMessage where
  marketState : MarketState
  ackId : BitVec 64
  productId : BitVec 64
  deriving DecidableEq, Repr

namespace MarketStateMessage

def encode (message : MarketStateMessage) : List UInt8 :=
  MarketState.encode message.marketState
    ++ (encodeUIntLE 8 message.ackId
    ++ (encodeUIntLE 8 message.productId))

def decode (bytes : List UInt8) : Option (MarketStateMessage × List UInt8) := do
  let (marketState, bytes) ← MarketState.decode bytes
  let (ackId, bytes) ← decodeUIntLE 8 bytes
  let (productId, bytes) ← decodeUIntLE 8 bytes
  pure ({ marketState, ackId, productId }, bytes)

@[simp] theorem encode_length (message : MarketStateMessage) : (encode message).length = 17 := by
  unfold encode
  simp only [List.length_append, MarketState.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : MarketStateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketStateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MarketState.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketStateMessage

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

/-- Disconnect Message: 9 bytes -/
structure DisconnectMessage where
  disconnectReason : BitVec 8
  expectedSequenceId : BitVec 32
  actualSequenceId : BitVec 32
  deriving DecidableEq, Repr

namespace DisconnectMessage

def encode (message : DisconnectMessage) : List UInt8 :=
  encodeUInt 1 message.disconnectReason
    ++ (encodeUIntLE 4 message.expectedSequenceId
    ++ (encodeUIntLE 4 message.actualSequenceId))

def decode (bytes : List UInt8) : Option (DisconnectMessage × List UInt8) := do
  let (disconnectReason, bytes) ← decodeUInt 1 bytes
  let (expectedSequenceId, bytes) ← decodeUIntLE 4 bytes
  let (actualSequenceId, bytes) ← decodeUIntLE 4 bytes
  pure ({ disconnectReason, expectedSequenceId, actualSequenceId }, bytes)

@[simp] theorem encode_length (message : DisconnectMessage) : (encode message).length = 9 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : DisconnectMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : DisconnectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end DisconnectMessage

/-- Any Payload, selected by Body Encoding -/
inductive Payload where
  | pricefeedBody (message : PricefeedBody) -- "PF" 0x5046
  | loginBody (message : LoginBody) -- "LG" 0x4C47
  | marketStateMessage (message : MarketStateMessage) -- "MS" 0x4D53
  | heartbeatMessage (message : HeartbeatMessage) -- "HB" 0x4842
  | disconnectMessage (message : DisconnectMessage) -- "DN" 0x444E
  deriving DecidableEq, Repr

namespace Payload

/-- The Body Encoding each message is sent under -/
def tag : Payload → BitVec 16
  | .pricefeedBody _ => 20550
  | .loginBody _ => 19527
  | .marketStateMessage _ => 19795
  | .heartbeatMessage _ => 18498
  | .disconnectMessage _ => 17486

def encode : Payload → List UInt8
  | .pricefeedBody message => PricefeedBody.encode message
  | .loginBody message => LoginBody.encode message
  | .marketStateMessage message => MarketStateMessage.encode message
  | .heartbeatMessage message => HeartbeatMessage.encode message
  | .disconnectMessage message => DisconnectMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 34359738365 := by
  cases message with
  | pricefeedBody inner =>
    have bound_inner := PricefeedBody.encode_length_le inner
    simp only [encode]
    omega
  | loginBody inner =>
    have bound_inner := LoginBody.encode_length_le inner
    simp only [encode]
    omega
  | marketStateMessage inner =>
    simp only [encode, MarketStateMessage.encode_length]
    omega
  | heartbeatMessage inner =>
    simp only [encode, HeartbeatMessage.encode_length]
    omega
  | disconnectMessage inner =>
    simp only [encode, DisconnectMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 20550 then (PricefeedBody.decode bytes).map fun (message, rest) => (.pricefeedBody message, rest)
  else if tag = 19527 then (LoginBody.decode bytes).map fun (message, rest) => (.loginBody message, rest)
  else if tag = 19795 then (MarketStateMessage.decode bytes).map fun (message, rest) => (.marketStateMessage message, rest)
  else if tag = 18498 then (HeartbeatMessage.decode bytes).map fun (message, rest) => (.heartbeatMessage message, rest)
  else if tag = 17486 then (DisconnectMessage.decode bytes).map fun (message, rest) => (.disconnectMessage message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Btp Message -/
structure BtpMessage where
  protocolId : Alpha 2
  version : BitVec 16
  sequenceId : BitVec 32
  payload : Payload
  deriving DecidableEq, Repr

namespace BtpMessage

def encodeBody (message : BtpMessage) : List UInt8 :=
  Payload.encode message.payload

def decodeBody (protocolId : Alpha 2) (version : BitVec 16) (sequenceId : BitVec 32) (bodyEncoding : BitVec 16) (bytes : List UInt8) : Option (BtpMessage × List UInt8) := do
  let (payload, bytes) ← Payload.decode bodyEncoding bytes
  pure ({ protocolId, version, sequenceId, payload }, bytes)

theorem decodeBody_encodeBody (message : BtpMessage) (rest : List UInt8) :
    decodeBody message.protocolId message.version message.sequenceId (Payload.tag message.payload) (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
  rw [Payload.decode_encode, some_bind]
  rfl

/-- Size rule: Body Length counts the bytes after it, so it is written from the body; the body has no bound the prefix must fit, so it is read by its content and the prefix is not checked; Protocol Id, Version, Sequence Id, Body Encoding are read ahead of it -/
def encode (message : BtpMessage) : List UInt8 :=
  Alpha.encode message.protocolId
    ++ (encodeUIntLE 2 message.version
    ++ (encodeUIntLE 4 message.sequenceId
    ++ (encodeUInt 2 (Payload.tag message.payload)
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) ((encodeBody message).length + 0)) ++ encodeBody message))))

def decode (bytes : List UInt8) : Option (BtpMessage × List UInt8) := do
  let (protocolId, bytes) ← Alpha.decode 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  let (sequenceId, bytes) ← decodeUIntLE 4 bytes
  let (bodyEncoding, bytes) ← decodeUInt 2 bytes
  let (_, bytes) ← decodeUIntLE 2 bytes
  (decodeBody protocolId version sequenceId bodyEncoding) bytes

@[simp] theorem decode_encode (message : BtpMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  exact decodeBody_encodeBody message rest

theorem encode_length_pos (message : BtpMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [Alpha.encode_length, encodeUIntLE_length, encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

end BtpMessage

end Omi.BitnomialBitnomialexchangePricefeedBtpV4
