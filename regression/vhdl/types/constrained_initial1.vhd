-- IEEE 1076-2008 6.4.2.2: a constant of an unconstrained array type
-- takes its index range from its value; 6.4.2.3 and 6.4.2.4: signals
-- and variables are declared with a constrained subtype, with or
-- without an initial value.

entity constrained_initial1 is
  port(
    clk : in bit;
    a   : in bit_vector(1 downto 0));
end;

architecture rtl of constrained_initial1 is

  subtype word is bit_vector(1 downto 0);

  constant zero : bit_vector := "00";
  signal s : bit_vector(1 downto 0) := "00";
  signal w : word := zero;
  signal n : bit_vector(zero'range);

begin

  process(clk)
    variable v : bit_vector(1 downto 0) := zero;
    variable u : word;
  begin
    if clk'event and clk = '1' then
      v := a;
      u := not v;
      s <= v;
      w <= u;
      n <= v xor u;
    end if;
  end process;

  p1: assert s = not w;
  p2: assert n = "11" or n = "00";

end;
