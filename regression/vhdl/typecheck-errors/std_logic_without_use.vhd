-- IEEE 1076-2008 12.4: std_logic is declared in package
-- ieee.std_logic_1164 and is not visible without a use clause.
entity std_logic_without_use is
  port(a : in std_logic; o : out std_logic); -- illegal: no use clause
end;
architecture rtl of std_logic_without_use is
begin
  o <= a;
end;
