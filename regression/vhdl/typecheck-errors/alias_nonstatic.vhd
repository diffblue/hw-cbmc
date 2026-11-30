-- IEEE 1076-2008 6.6.2: the name of an object alias must be a static
-- name; the index is a signal
entity alias_nonstatic is
  port(v : in bit_vector(7 downto 0); i : in integer range 0 to 7;
       y : out bit);
end;
architecture rtl of alias_nonstatic is
  alias element is v(i);
begin
  y <= element;
end;
