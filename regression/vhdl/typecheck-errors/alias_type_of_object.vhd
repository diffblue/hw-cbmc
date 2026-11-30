-- IEEE 1076-2008 6.6.3: a non-object alias of a type requires a type
-- mark; a signal is not a type
entity alias_type_of_object is
  port(v : in bit_vector(7 downto 0); y : out bit);
end;
architecture rtl of alias_type_of_object is
  alias t is v;
  signal s : t(3 downto 0);
begin
  y <= s(0);
end;
