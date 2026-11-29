-- IEEE 1076-2008 6.6.2: the subtype of an object alias of an array
-- must have the same number of elements as the aliased object
entity alias_length is
  port(v : in bit_vector(7 downto 0); y : out bit);
end;
architecture rtl of alias_length is
  alias high : bit_vector(2 downto 0) is v(7 downto 4);
begin
  y <= high(0);
end;
