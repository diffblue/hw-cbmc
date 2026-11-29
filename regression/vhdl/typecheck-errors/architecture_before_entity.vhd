-- IEEE 1076-2008 13.1 and 13.5: a secondary unit may be analyzed only
-- after its primary unit; the architecture names an entity that has not
-- been declared yet.
architecture rtl of architecture_before_entity is -- illegal: entity not yet declared
begin
end;
entity architecture_before_entity is
end;
