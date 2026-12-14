-- IEEE 1076-2008 3.2.4: entity statements shall be passive; a selected
-- signal assignment is a concurrent signal assignment (11.6), and is
-- not permitted.
entity entity_selected_assignment is
  port(a : in bit; o : out bit);
begin
  with a select
    o <= '1' when '0', -- illegal: a signal assignment is not passive
         '0' when others;
end;
architecture rtl of entity_selected_assignment is
begin
end;
