-- IEEE 1076-2008 6.6: the aliased name must be declared
entity alias_undeclared is
  port(v : in bit_vector(7 downto 0); y : out bit);
end;
architecture rtl of alias_undeclared is
  alias a is w;
begin
  y <= a(0);
end;
