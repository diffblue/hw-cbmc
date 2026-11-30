-- IEEE 1076-2008 6.6.2 c): the base type of the subtype indication of an
-- object alias must be that of the aliased object
entity alias_base_type is
  port(v : in bit_vector(7 downto 0); y : out bit);
end;
architecture rtl of alias_base_type is
  alias b : boolean is v(0);
begin
  y <= '1' when b else '0';
end;
