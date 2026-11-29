-- IEEE 1076-2008 6.6.3: a non-object alias has no subtype indication
entity alias_type_subtype is
  port(v : in bit_vector(7 downto 0); y : out bit);
end;
architecture rtl of alias_type_subtype is
  alias nibble : bit_vector(3 downto 0) is bit_vector;
begin
  y <= v(0);
end;
