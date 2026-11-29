-- IEEE 1076-2008 9.2.3: the matching relational operators are not
-- defined on boolean
entity matching_boolean is
  port(a, b : in boolean; y : out bit);
end;
architecture rtl of matching_boolean is
begin
  y <= a ?= b;
end;
