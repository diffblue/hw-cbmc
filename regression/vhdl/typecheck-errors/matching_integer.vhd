-- IEEE 1076-2008 9.2.3: the matching relational operators are
-- defined on bit, std_ulogic and their vectors only
entity matching_integer is
  port(a, b : in integer; y : out bit);
end;
architecture rtl of matching_integer is
begin
  y <= a ?>= b;
end;
