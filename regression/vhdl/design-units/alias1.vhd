-- IEEE 1076-2008 6.6: an object alias of a slice, and a non-object
-- alias of a type
entity alias1 is
  port(v : in bit_vector(7 downto 0); y : out bit_vector(3 downto 0));
end;
architecture rtl of alias1 is
  alias high_nibble : bit_vector(3 downto 0) is v(7 downto 4);
  alias nibble is bit_vector;
  -- IEEE 1076-2008 6.6.3: the type alias denotes the type
  signal low_nibble : nibble(3 downto 0);
begin
  y <= high_nibble;
  low_nibble <= v(3 downto 0);
  p1: assert y = v(7 downto 4);
  p2: assert high_nibble(3) = v(7);
  p3: assert low_nibble = v(3 downto 0);
  p4: assert high_nibble'left = 3 and high_nibble'length = 4;
end;
