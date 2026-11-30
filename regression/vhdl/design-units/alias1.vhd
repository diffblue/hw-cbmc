-- IEEE 1076-2008 6.6: an object alias of a slice, and a non-object
-- alias of a type
entity alias1 is
  port(v : in bit_vector(7 downto 0); y : out bit_vector(3 downto 0));
end;
architecture rtl of alias1 is
  alias high_nibble : bit_vector(3 downto 0) is v(7 downto 4);
  alias nibble is bit_vector;
begin
  y <= high_nibble;
  p1: assert y = v(7 downto 4);
  p2: assert high_nibble(3) = v(7);
end;
