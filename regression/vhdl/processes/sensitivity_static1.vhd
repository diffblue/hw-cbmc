-- IEEE 1076-2008 11.3: each entry of a sensitivity list is a static
-- signal name (8.1): a signal or port, an indexed name with a static
-- index, a slice with a static range, or a record element.

entity sensitivity_static1 is
  port(
    clk : in bit;
    a   : in bit_vector(3 downto 0);
    o   : out bit);
end;

architecture rtl of sensitivity_static1 is

  type pair is record
    x, y : bit;
  end record;

  constant i : natural := 2;
  signal s : bit_vector(3 downto 0) := "0000";
  signal r : pair := ('0', '0');
  signal t : bit := '0';

begin

  -- a port, a signal, a static indexed name, a slice, a record element
  process(clk, s, a(i), a(3 downto 2), r.x)
  begin
    t <= a(i) xor r.x;
  end process;

  process(clk)
  begin
    if clk'event and clk = '1' then
      s <= a;
      r.x <= a(0);
    end if;
  end process;

  o <= t;

  p1: assert t = (a(2) xor r.x);

end;
